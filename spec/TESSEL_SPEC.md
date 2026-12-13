# Tessel — Référence complète du langage

> Version 1 — implémentation de référence en OCaml (`tesselc`).
> Cette spécification remplace les descriptions précédentes : les formulations
> empruntées à d'autres langages ont été retirées, la grammaire ci-dessous est
> celle réellement implémentée.

Tessel est un langage de programmation complet conçu pour le calcul numérique,
les tenseurs et le parallélisme, avec :

- des **tenseurs dont les dimensions sont portées par le type** (`Tensor<T, [D1, D2]>`) ;
- un **système d'effets** statique (`! {IO, Alloc, GPU, ...}`) avec handlers ;
- un **ownership à portée de bloc** (`borrow`, `owned`, `mut`) sans annotations de durée de vie ;
- des **kernels purs** parallélisables avec schedules CPU/GPU déclaratifs ;
- des **pipelines** composés et vérifiés ;
- des **macros hygiéniques**, du code exécuté à la compilation (`comptime`),
  des tests et benchmarks intégrés.

---

## 1. Types et valeurs

### 1.1 Types primitifs

| Type | Description |
|------|-------------|
| `i8, i16, i32, i64` | entiers signés |
| `u8, u16, u32, u64` | entiers non signés |
| `f16, f32, f64` | flottants |
| `bool` | booléen |
| `char` | caractère Unicode (scalaire) |
| `String` | chaîne UTF-8 |
| `Nat` | entier naturel (dimensions uniquement) |
| `usize` | taille / index |
| `()` | type unité |

Les littéraux numériques sont polymorphes : `let x: u8 = 42` est valide,
`let x = 42` donne un `i32`, `3.14` un `f64`. Les suffixes sont explicites :
`42u8`, `3.14f32`.

### 1.2 Types composés

| Type | Description |
|------|-------------|
| `Tensor<T, [D1, D2, ...]>` | tenseur, dimensions dans le type |
| `Vec<T>` | vecteur dynamique |
| `VecDeque<T>` | file à double extrémité |
| `HashMap<K, V>` / `BTreeMap<K, V>` | tables associatives |
| `HashSet<T>` / `BTreeSet<T>` | ensembles |
| `Option<T>` | `Some(T)` ou `None` |
| `Result<T, E>` | `Ok(T)` ou `Err(E)` |
| `(T1, T2, ...)` | tuple |
| `[T; N]` | tableau statique |
| `fn(A, B) -> C ! {E}` | fonction de première classe |
| `borrow T` / `owned T` / `mut T` | qualificatifs d'ownership |
| `Self` | type courant dans un `impl` |

### 1.3 Ownership

| Qualificatif | Signification |
|---|---|
| *(absent)* | emprunt implicite en lecture seule — aucune capture |
| `borrow T` | lecture seule, l'appelant garde la valeur |
| `owned T` | transfert — la valeur est consommée (`E-OWN-001` si réutilisée) |
| `mut T` | mutation explicite (effet `Mut`) |

Les durées de vie sont celles des blocs : aucune annotation n'est nécessaire.
Un passage à un paramètre `owned` déplace la variable ; un passage à un
paramètre non qualifié ou `borrow` ne la déplace pas. Les types copiés
(nombres, `bool`, `char`) ne sont jamais déplacés.

### 1.4 Effets

```
! {}                pur
! {IO}              entrées/sorties
! {Alloc}           allocation
! {Net}             réseau
! {FS}              système de fichiers
! {Threads}         parallélisme
! {GPU}             exécution GPU
! {Async}           asynchrone
! {Random}          aléatoire
! {Panic}           peut paniquer
! {Fail<E>}         peut échouer avec E
! {Mut}             mutation
! {IO, GPU, Alloc}  union
```

Les effets sont **vérifiés** : toute fonction qui effectue un effet doit le
déclarer (`E-EFFECT-001` sinon). Les kernels doivent être purs (seule
l'allocation est permise).

Effets personnalisés et handlers :

```tessel
effect Log {
    fn log(msg: String) -> ()
}

fn quiet() -> () ! {IO} {
    handle log("hello") with {
        Log => fn(op, resume) {
            resume(())
        }
    }
}
```

`resume(v)` reprend la computation avec la valeur `v`. `fail(e)` déclenche
l'effet `Fail<E>`, interceptable par un handler.

---

## 2. Déclarations

### 2.1 `fn` — fonction

```tessel
fn add(x: i32, y: i32) -> i32 {
    x + y
}

fn read_file(path: String) -> Result<String, IoError> ! {IO, Alloc} {
    io::read_file(path)
}
```

- `pub fn` exporte la fonction depuis son module ;
- génériques : `fn map<A, B, E>(xs: Vec<A>, f: fn(A) -> B ! E) -> Vec<B> ! E` ;
- contraintes : `fn foo<T>(x: T) -> T where T: Hash + Eq { ... }` ;
- la dernière expression d'un bloc est la valeur de retour ; `return e` explicite possible.

### 2.2 `kernel` — calcul pur parallélisable

```tessel
kernel blur(img: borrow Tensor<f64, [H, W]>) -> owned Tensor<f64, [H, W]>
where H, W : Nat
{
    out[i, j] = (img[i - 1, j] + img[i + 1, j]
               + img[i, j - 1] + img[i, j + 1]) / 4.0
}
```

- `out` est le tenseur de sortie, implicitement alloué ;
- une affectation `out[i, j, c] = e` dont les indices sont des variables
  définit un **calcul élément par élément** : les indices sont implicitement
  parcourus sur toute la sortie ;
- pureté vérifiée (`E-EFFECT-001` si IO/mutation/panic) ;
- shapes vérifiées à l'appel (`E-SHAPE-001`).

### 2.3 `pipeline` — composition vérifiée

```tessel
kernel bright(t: Tensor<f64, [H, W]>) -> Tensor<f64, [H, W]> where H, W : Nat {
    out[i, j] = t[i, j] * 1.1
}

pipeline brighten : Tensor<f64, [H, W]> -> Tensor<f64, [H, W]> {
    blur |> bright
}
```

Chaque étape doit être unaire ; les types s'enchaînent (`E-TYPE-001` sinon) ;
les effets sont l'union des étapes. Un pipeline s'appelle comme une fonction.

### 2.4 `schedule` — stratégie d'exécution

```tessel
schedule blur = CPU {
    tile: (32, 32)
    order: row_major
    vectorize: 8
    parallelize: threads
    boundary: clamp
}

schedule blur = GPU {
    tile: (128, 128)
    order: (block, thread)
    shared: true
    boundary: clamp
    target: cuda
}
```

| Champ | Valeurs | Description |
|-------|---------|-------------|
| `tile` | `(N, M, ...)` | taille des tuiles |
| `vectorize` | entier | largeur de vectorisation |
| `parallelize` | `threads \| auto \| none` | parallélisation |
| `order` | `row_major \| column_major \| hilbert \| morton` | ordre d'itération |
| `boundary` | `clamp \| zero_pad \| wrap \| reflect` | politique de bordure |
| `shared` | `true \| false` | mémoire partagée |
| `target` | `cpu \| cuda \| vulkan \| metal \| wasm` | cible |

Un schedule GPU sans `boundary` est refusé (`E-SCHED-001`). La politique de
bordure s'applique aux lectures hors bornes **dans le kernel**. Le runtime
exécute réellement le tuilage, l'ordre (y compris courbes de Hilbert et
Z-order) et le parallélisme par threads.

### 2.5 `struct`, `enum`, `trait`, `impl`

```tessel
struct Point {
    x: f64,
    y: f64,
}

enum Shape {
    Circle(f64),
    Rectangle(f64, f64),
}

trait Hash {
    fn hash(&self) -> u64
}

impl Point {
    fn new(x: f64, y: f64) -> Point {
        Point { x, y }
    }
    fn length(&self) -> f64 {
        math::sqrt(self.x * self.x + self.y * self.y)
    }
    fn translate(&mut self, dx: f64) {
        self.x += dx
    }
}

impl Hash for String {
    fn hash(&self) -> u64 {
        self.len() as u64
    }
}
```

`self`, `&self`, `&mut self` — un `impl` de trait doit fournir tous les
méthodes du trait (et les types associés `type Item`).

### 2.6 Autres déclarations

```tessel
tile T32 = (32, 32)

import "./blur.tes" as blur_mod     // fichier local (.tes obligatoire : E-FILE-001 sinon)
import std::io                      // module standard
import std::io::{read_file, write_file}
import my_pkg::filter

effect Log {
    fn log(msg: String) -> ()
}

type Image = Tensor<u8, [H, W, 3]>   // alias de type

const FIB_10: usize = comptime fib(10)

macro assert(cond) {
    if !cond { panic("assertion failed: " + stringify(cond)) }
}

let x = 42        // en tête de fichier : constante globale
```

Modules : `pub` exporte ; les items non `pub` restent privés. Les imports
fichier exigent l'extension `.tes` (`E-IMPORT-002`).

---

## 3. Expressions

### 3.1 Littéraux et opérateurs

```tessel
42  42u8  3.14  3.14f32  true  false  'a'  '\n'  "hello"  ()
[1, 2, 3]      // tableau
[e; n]         // tableau répété
(1, "a", true) // tuple
0..N           // plage
```

| Famille | Opérateurs |
|---|---|
| arithmétique | `+ - * / % **` (`**` flottants) |
| comparaison | `== != < <= > >=` |
| logique | `&& \|\| !` |
| bits | `& \| ^ ~ << >>` |
| composition | `\|>` (pipeline), `?` (propagation d'erreur) |
| affectation | `= += -= *= /= %= &= \|= ^=` |
| accès | `.` (champ/méthode), `::` (module) |
| cast | `as` |

### 3.2 Interpolation de chaînes

```tessel
let msg = "index {i} out of bounds (N = {N})"
```

Toute expression entre `{}` est convertie en texte.

### 3.3 Contrôle

```tessel
if cond { ... } else if cond2 { ... } else { ... }

match x {
    0 => "zero",
    1..9 => "small",
    n if n < 0 => "negative",
    _ => "other",
}

while cond { ... }
loop { ... break v ... }
for i in 0..N { ... }
for x in vec { ... }
```

Motifs : littéraux, plages `a..b`, gardes `if`, tuples, tableaux, motifs de
constructeurs (`Some(x)`, `Ok(v)`, `IoError::NotFound`), motifs de struct
(`Point { x, y }`), alternation `p1 | p2`, `_`.

### 3.4 Réductions

```tessel
sum(x[k] for k in 0..N)
min(x[k] for k in 0..N)
max(x[k] for k in 0..N)
fold(acc + x[k] for k in 0..N) init 0     // 'acc' est l'accumulateur
```

### 3.5 Tenseurs

```tessel
img[i, j, c]        // accès scalaire
img[i - 1, j, c]    // index calculé
img[bi, bj]         // découpe par tuile (tiles)
out[i, j] = ...     // définition de sortie de kernel
```

Constructeurs : `tensor::zeros::<T>([N, M])`, `ones`, `randn`,
`from_slice([1.0, 2.0])`, `reshape(t, [N, M])`, `matmul(a, b)`,
`transpose(t)`.

### 3.6 Effets, concurrence, asynchrone

```tessel
handle risky() with {
    Fail => fn(err, resume) { resume(0) }
}

handle matmul(A, B) with CPU { tile: (32, 32) } in {
    matmul(A, B)
}

scope {
    spawn compute_a()      // threads parallèles
    spawn compute_b()      // join automatique à la fin du scope
}

async fn fetch(url: String) -> String ! {Async} { ... }
let resp = fetch(url).await
```

### 3.7 Lambdas

```tessel
let double = |x| x * 2
let nothing = || println("hi")
xs.iter(|x| println(x))
```

### 3.8 Autres formes

```tessel
comptime fib(20)      // exécution à la compilation (doit être pur)
stringify(1 + 2)      // "1 + 2" — texte source de l'expression
unsafe { ... }        // désactive les vérifications de bornes
x?                    // propagation de Err dans une fonction Result
tiles(M, 32)          // itère les tuiles de taille 32
```

Fonctions spéciales : `main`, `panic(msg)` (`! {Panic}`), `fail(e)`
(`! {Fail<E>}`), `unreachable()`, `todo()`, `assert`, `assert_eq`, `assert_ne`.

---

## 4. Gestion des erreurs — 3 niveaux

**1. Compilation (refus net)** — codes de diagnostic :

| Code | Erreur |
|------|--------|
| `E-SHAPE-001` | shapes incompatibles (`matmul([3,4], [7,5])`) |
| `E-TYPE-001` | types incompatibles |
| `E-EFFECT-001` | effet manquant / kernel impur |
| `E-OWN-001` | usage après move, move d'une valeur empruntée |
| `E-SCHED-001` | schedule invalide (GPU sans boundary, champ inconnu) |
| `E-FILE-001` / `E-IMPORT-002` | fichier/import invalide (extension `.tes`) |
| `E-MACRO-001` | macro mal appelée |
| `E-PARSE-001` / `E-LEX-001` | erreur de syntaxe / lexicale |

**2. Runtime récupérable** — `Result<T, E>` + `?` :

```tessel
fn load(path: String) -> Result<String, IoError> ! {IO, Alloc} {
    let content = io::read_file(path)?
    Ok(content)
}
```

**3. Runtime fatal** — `panic(msg)` (déclaré `! {Panic}`, interdit dans un kernel).

---

## 5. Stdlib

| Module | Fonctions |
|--------|-----------|
| `std::io` | `print`, `println`, `read_file`, `write_file`, `read_image`, `write_image`, `stdin`, `stdout` |
| `std::fs` | `open`, `read_dir`, `metadata`, `remove`, `rename` |
| `std::net` | `TcpListener::bind`, `TcpStream::connect`, `HttpServer::bind` |
| `std::collections` | `Vec`, `VecDeque`, `HashMap`, `BTreeMap`, `HashSet`, `BTreeSet` (méthodes `push/pop/get/insert/remove/len/keys/values/...`) |
| `std::tensor` | `zeros`, `ones`, `randn`, `from_slice`, `reshape`, `matmul`, `transpose` (+ méthodes `len/dims/sum/clone/to_vec`) |
| `std::thread` | `spawn`, `sleep`, `current_id` |
| `std::sync` | `channel`, `Mutex::new` (`send`, `recv`, `try_recv`, `lock`) |
| `std::time` | `now`, `Duration::from_secs`, `Duration::from_millis` |
| `std::math` | `sqrt`, `abs`, `pow`, `sin`, `cos`, `tan`, `exp`, `log`, `floor`, `ceil`, `pi`, `e`, `min`, `max` |
| `std::string` | `len`, `is_empty`, `split`, `trim`, `to_uppercase`, `to_lowercase`, `contains`, `starts_with`, `ends_with`, `chars`, `parse`, `slice`, `replace` |
| `std::path` | `exists`, `extension`, `file_name`, `parent` |
| `std::process` | `exit`, `env::var`, `args`, `Command::new(..).args(..).spawn()/output()` |

Les images sont lues/écrites au format PPM/PGM ; les appels réseau utilisent
de vraies sockets.

---

## 6. Outils

```bash
tesselc check file.tes                 # vérification frontend complète
tesselc run file.tes                   # vérifie et exécute main()
tesselc build file.tes -o out.tir      # compile vers le TIR
tesselc ir file.tes                    # affiche l'IR (forme ANF normalisée)
tesselc fmt file.tes [--check]         # formateur canonique
tesselc test file.tes                  # lance les #[test]
tesselc bench file.tes                 # lance les #[bench]
tesselc repl                           # interprète interactif
```

Tests intégrés :

```tessel
#[test]
fn test_add() {
    assert_eq(add(1, 2), 3)
}

#[test]
#[should_panic]
fn test_panic() {
    panic("expected")
}

#[bench]
fn bench_matmul(b: &mut Bencher) {
    b.iter(|| matmul(a, b))
}
```

REPL : `let x = 42` affiche `x : i32 = 42`, `:type expr` affiche un type,
les déclarations restent en mémoire.

---

## 7. Sémantique d'exécution (implémentation v1)

- **Frontend complet** : lexer, parser, inférence de types générique,
  vérification des shapes tenseurs, du système d'effets, de l'ownership,
  des schedules, des traits et des pipelines.
- **Runtime** : interpréteur exécutant les kernels avec tuilage réel,
  ordres `row_major`/`column_major`/`hilbert`/`morton`, vectorisation par
  groupes de lanes, parallélisme par threads, politiques de bordure,
  handlers d'effets (contrôle délimité), concurrence structurée `scope/spawn`,
  `async/await`, `comptime`, macros hygiéniques.
- **Cibles** : la v1 s'exécute sur CPU (l'interpréteur est la machine
  d'exécution de référence). Les backends GPU (`cuda`, `vulkan`, `metal`) et
  l'émission de code natif/WASM ne sont pas inclus dans cette version ; un
  schedule ou un `--target` GPU produit l'erreur explicite `E-SCHED-001`
  plutôt qu'un faux backend.
