module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Pull
import Mathlib.Tactic.Ring

/-! Contracting one marked slot either removes its pair or moves
the mark to the other end of an incident pair. This recursion applies
also when the prescribed sites coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology ComplexConjugate

open Finset

variable {V I : Type} [DecidableEq I] [DecidableEq V]

def diagram (m : Bool) (p q : I → V) (f : I → Fin 2) (s : Finset I) : Obs V :=
  ∏ i ∈ s, pair m (f i) (p i) (q i)

def degree (p q : I → V) (s : Finset I) (i : I) : ℕ :=
  (if q i = p i then 1 else 0) + ∑ j ∈ s.erase i, Pull.orderAt (p i) (p j) (q j)

variable {i j : I} {s : Finset I}

omit [DecidableEq V] in
private theorem relocate (m : Bool) (p q : I → V) (f : I → Fin 2)
    (hi : i ∈ s) (hj : j ∈ s.erase i) (x : V) :
    pair m (f i) x (q i) * diagram m p q f ((s.erase i).erase j) =
      diagram m (Function.update p i x) q f (s.erase j) := by
  have hji := (mem_erase.mp hj).1
  have h : i ∈ s.erase j := mem_erase.mpr ⟨hji.symm, hi⟩
  unfold diagram
  rw [erase_right_comm, ← mul_prod_erase _ _ h, Function.update_self]
  exact congrArg (_ * ·) <| prod_congr rfl fun l hl => by
    rw [Function.update_of_ne (mem_erase.mp hl).1]

omit [DecidableEq V] in
private theorem transfer (m : Bool) (p q : I → V) (f : I → Fin 2)
    (hi : i ∈ s) (hj : j ∈ s.erase i) (x : V) :
    (leg m (f i) x * diagram m p q f ((s.erase i).erase j)) *
      (weight m • leg m (dual m (f i)) (q i)) =
        diagram m (Function.update p i x) q f (s.erase j) := by
  rw [← relocate m p q f hi hj, pair, mul_smul_comm, smul_mul_assoc]
  congr 1
  ring

variable [Fintype V]

def read (m : Bool) (p q : I → V) (f : I → Fin 2) (s : Finset I) :=
  mean (diagram m p q f s)

def through (m : Bool) (p q : I → V) (f : I → Fin 2) (s : Finset I) (i j : I) :=
  (if p j = p i ∧ f j = dual m (f i) then
    read m (Function.update p i (q j)) q f (s.erase j) else 0) +
  (if q j = p i ∧ f j = f i then
    read m (Function.update p i (p j)) q f (s.erase j) else 0)

private theorem contribution (m : Bool) (p q : I → V) (f : I → Fin 2)
    (hi : i ∈ s) (hj : j ∈ s.erase i) :
    mean ((Pull.emit m (f i) (f j) (p i) (p j) (q j) *
      diagram m p q f ((s.erase i).erase j)) * (weight m • leg m (dual m (f i)) (q i))) =
        through m p q f s i j := by
  simp only [Pull.emit, through, read, add_mul, ite_mul, zero_mul, map_add,
    apply_ite mean, map_zero, transfer m p q f hi hj]

theorem recurse (m : Bool) (p q : I → V) (f : I → Fin 2) (hi : i ∈ s) :
    (1 + (degree p q s i : ℝ)) * read m p q f s =
      (if q i = p i then read m p q f (s.erase i) else 0) +
        ∑ j ∈ s.erase i, through m p q f s i j := by
  have h := ((Pull.tail m (f i) (p i) (q i)).mul
    (Pull.prod (s.erase i) (fun j => Pull.link m (f i) (f j) (p i) (p j) (q j)))).contract_mean
  have he : leg m (f i) (p i) *
      ((weight m • leg m (dual m (f i)) (q i)) * diagram m p q f (s.erase i)) =
        diagram m p q f s := by
    rw [← mul_assoc, mul_smul_comm]
    exact mul_prod_erase s (fun l => pair m (f l) (p l) (q l)) hi
  rw [map_add, sum_mul, map_sum] at h
  unfold diagram at he
  rw [he] at h
  refine h.trans (congrArg₂ (· + ·) ?_ (sum_congr rfl fun j hj => contribution m p q f hi hj))
  split <;> simp [read, diagram]

/-- Every fully specified product has nonnegative angular integral.
At each contraction exactly one pair disappears. -/
theorem read_nonneg (m : Bool) (p q : I → V) (f : I → Fin 2) (s : Finset I) :
    0 ≤ read m p q f s := by
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp [read, diagram]
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 1 + (degree p q s i : ℝ))
    rw [recurse m p q f hi]
    apply add_nonneg
    · exact ite_nonneg (ih _ (erase_ssubset hi) _) le_rfl
    · refine sum_nonneg fun j hj => ?_
      have hsub := erase_ssubset (mem_of_mem_erase hj)
      exact add_nonneg (ite_nonneg (ih _ hsub _) le_rfl) (ite_nonneg (ih _ hsub _) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end
