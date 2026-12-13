(* span.ml — source positions for diagnostics *)
type t = { file : string; line : int; col : int }

let dummy = { file = "<none>"; line = 0; col = 0 }
let make file line col = { file; line; col }
let to_string s = Printf.sprintf "%s:%d:%d" s.file s.line s.col

(* An error carrying a Tessel diagnostic code, e.g. E-TYPE-001 *)
exception Error of string * string * t   (* code, message, span *)

let fail code msg sp = raise (Error (code, msg, sp))
