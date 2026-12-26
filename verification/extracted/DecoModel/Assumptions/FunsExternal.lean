-- [deco_core]: external functions.
-- Seeded by hax from Extraction/FunsExternal_Template.lean: fill the holes.
-- hax never modifies this file; after re-extraction, compare it against the
-- regenerated template to see what changed.
module
public import Aeneas
public import CoreModels
public import DecoModel.Extraction.Types
@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048
open deco_core

/-! Models of Rust library functions that the pinned hax release lacks.

**Trusted**: nothing checks these against Rust. Each follows the documentation
of the function it is named after. When hax gains one of them, the duplicate
name fails the build, and the model here can go. -/
namespace CoreModels.core

/-! `Ord::max` returns the second argument when the two are equal, `Ord::min`
the first. `Ord::clamp` panics when the bounds are the wrong way round. -/

def cmp.Ord.max.default {T : Type _} (inst : cmp.Ord T) (x y : T) : RustM T := do
  let c ← inst.cmp x y
  match c with
  | .Greater => ok x
  | _ => ok y
def cmp.Ord.min.default {T : Type _} (inst : cmp.Ord T) (x y : T) : RustM T := do
  let c ← inst.cmp x y
  match c with
  | .Greater => ok y
  | _ => ok x
def cmp.Ord.max {T : Type _} (inst : cmp.Ord T) := cmp.Ord.max.default inst
def cmp.Ord.min {T : Type _} (inst : cmp.Ord T) := cmp.Ord.min.default inst
def cmp.Ord.clamp {T : Type _} (inst : cmp.Ord T) (x lo hi : T) : RustM T := do
  let c ← inst.cmp lo hi
  match c with
  | .Greater => fail .panic
  | _ =>
    let y ← cmp.Ord.max inst x lo
    cmp.Ord.min inst y hi

/-! `Option<&T>::copied`. Aeneas models a shared reference as its value. -/

def option.OptionShared0T.copied {T : Type _} (_ : marker.Copy T)
    (o : option.Option T) : RustM (option.Option T) := ok o

/-! Shifts. `wrapping_shl` takes the distance modulo 64; the checked ones return
`None` from 64 on. -/

def num.U64.wrapping_shl (x : Std.U64) (s : Std.U32) : RustM Std.U64 := do
  let m ← s % 64#u32
  x <<< m
def num.U64.checked_shl (x : Std.U64) (s : Std.U32) : RustM (option.Option Std.U64) := do
  if s < 64#u32 then let r ← x <<< s; ok (.Some r) else ok .None
def num.U64.checked_shr (x : Std.U64) (s : Std.U32) : RustM (option.Option Std.U64) := do
  if s < 64#u32 then let r ← x >>> s; ok (.Some r) else ok .None

/-! `-i64::MIN` saturates to `i64::MAX`. -/

def num.I64.saturating_neg (x : Std.I64) : RustM Std.I64 := num.I64.saturating_sub 0#i64 x
def num.I64.saturating_abs (x : Std.I64) : RustM Std.I64 :=
  if x < 0#i64 then num.I64.saturating_sub 0#i64 x else ok x

/-! The default of `&[T]` is the empty slice. -/

def Shared0Slice.Insts.CoreDefaultDefault (T : Type _) : default.Default (Slice T) :=
  { default := ok (Slice.new T) }
end CoreModels.core
