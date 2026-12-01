import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4466_aux

def bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
def InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
noncomputable def hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
def rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1))

def zeroPoint : Fin 4 → Bool := fun _ => false

def coeff (p : Fin 4 → Bool) : ZMod 3 :=
  match (∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) with
  | 1 | 2 | 4 => 2
  | 7 => 1
  | _ => 0

theorem zeroExcluded : zeroPoint ∉ rel := by decide +kernel

theorem weights : (∑ p ∈ rel, coeff p) = 1 := by decide +kernel

theorem coordinates : ∀ i : Fin 4, (∑ p ∈ rel, coeff p * bit 3 (p i)) = bit 3 (zeroPoint i) := by
  decide +kernel

theorem zeroInHull : zeroPoint ∈ hull 3 rel := by
  classical
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, coeff, weights, coordinates⟩

end PEqualNP.Outside.L_lib_4466_aux

theorem PEqualNP.Outside.L_lib_4466 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel) := by
  open PEqualNP.Outside.L_lib_4466_aux in
  change rel ≠ hull 3 rel
  intro h
  exact zeroExcluded (h.symm ▸ zeroInHull)
