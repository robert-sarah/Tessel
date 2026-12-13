# Tessel

Langage de programmation complet (tenseurs, effets, ownership, parallélisme),
avec son compilateur et son runtime écrits en **OCaml**.

## Contenu

```
tessel/
├── compiler/          compilateur tesselc (OCaml, sans dépendance externe)
│   ├── src/           lexer, parser, typecheck (types/shapes/effets/ownership),
│   │                  interpréteur (kernels parallèles, handlers d'effets),
│   │                  stdlib, formateur, IR (TIR), macros, driver
│   ├── bin/main.ml    CLI : build/check/run/ir/fmt/test/bench/repl
│   └── build.sh       construction avec ocamlc uniquement
├── spec/              référence du langage (spec/TESSEL_SPEC.md)
├── tests/             programmes de test + tests d'erreurs statiques
└── docs/              description d'origine
```

## Construction

```bash
cd compiler && ./build.sh        # produit compiler/tesselc
```

Prérequis : un compilateur OCaml (4.14+ / 5.x, bytecode suffit).
Aucune dépendance externe : le lexer et le parser sont écrits à la main,
la stdlib s'appuie uniquement sur `unix`, `str`, `threads` (fournis avec OCaml).

## Utilisation

```bash
./compiler/tesselc run tests/test_basics.tes      # exécute main()
./compiler/tesselc test tests/test_kernel.tes     # lance les #[test]
./compiler/tesselc check tests/test_basics.tes    # vérification statique
./compiler/tesselc ir tests/test_basics.tes       # IR normalisée (ANF)
./compiler/tesselc fmt tests/test_basics.tes      # formateur
./compiler/tesselc repl                           # REPL interactif
```

Tests de bout en bout :

```bash
cd tests && ./run_tests.sh
```

## Vérifications statiques

- **Types & génériques** avec inférence (`E-TYPE-001`)
- **Shapes de tenseurs** symboliques (`E-SHAPE-001`) : `matmul([3,4], [7,5])` est refusé
- **Système d'effets** (`E-EFFECT-001`) : tout effet doit être déclaré, les kernels sont purs
- **Ownership** scope-based (`E-OWN-001`) : usage après move, move d'une valeur empruntée
- **Schedules** (`E-SCHED-001`) : champs valides, GPU exige une politique de bordure
- **Modules** : extension `.tes` obligatoire (`E-FILE-001`, `E-IMPORT-002`)

## Exécution

L'interpréteur est la machine d'exécution de référence de la v1 : il exécute
réellement le tuilage des kernels, les ordres d'itération (`row_major`,
`column_major`, `hilbert`, `morton`), la vectorisation par groupes de lanes,
le parallélisme par threads, les politiques de bordure, les handlers d'effets
(contrôle délimité), `scope { spawn ... }`, `async/await`, `comptime` et les
macros hygiéniques.

Voir `spec/TESSEL_SPEC.md` pour la référence complète du langage.
