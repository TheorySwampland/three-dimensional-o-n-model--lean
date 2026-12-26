module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Fixed.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Passage.Exchange

/-! Separate sampling of the sites from the independent assignments
of their copies. Concatenating the positive words preserves every
assignment and its full multiplicity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Cloud (Stage spot sample)
open Replica.Free (Dose Legs)
open Replica.Probe (assign)
open Collision.Ring (Stack)
open Collision.Projection (Reading full fold applyWord)
open Pole (tip remote)
open List (replicate)

private noncomputable def allocate (p : List Site) (F : Legs → ℝ) :=
  (∑ σ, F (assign p σ)) / 2^p.length

private theorem fold_allocate (x : Dose) (k : ℕ) (F : Legs → ℝ) :
    fold x k F = sample (replicate k x) (fun p => allocate p F) := rfl

private theorem allocate_sample (p : List Site) (L : List Dose) (F : Legs → List Site → ℝ) :
    allocate p (fun U => sample L (fun q => F U q)) =
      sample L (fun q => allocate p (fun U => F U q)) := by
  simp only [allocate, div_eq_mul_inv, Cloud.sample_mul, Cloud.sample_sum]

private theorem allocate_append (p r : List Site) (F : Legs → ℝ) :
    allocate p (fun U => allocate r (fun V => F (U ++ V))) = allocate (p ++ r) F := by
  simp only [allocate, Terminal.sum_assign_append, ← Finset.sum_div, div_div,
    List.length_append, pow_add, mul_comm ((2 : ℝ) ^ r.length)]

private theorem allocate_avg (p q : List Site) (F : Reading) :
    allocate q (fun V => allocate p (fun U => F U V)) = Odd.avg p q F := by
  simp only [allocate, Odd.avg, ← Finset.sum_div, div_div, pow_add]
  rw [Finset.sum_comm]

private theorem allocate_fixed (ν : State) (z : UnitFn) (S : Stack) (n : ℕ)
    (P N : Legs) (q p r : List Site) :
    allocate q (fun V => allocate p (fun U => allocate r (fun W =>
      S.read ν z n (U ++ W ++ P) (N ++ V)))) = fixed ν z S n (p ++ r) q P N := by
  have he (U V : Legs) : S.read ν z n (U ++ P) (N ++ V) = extra ν z S n U V P N :=
    Ring.scaled_perm ν z n (S.field z n) Finset.univ List.perm_append_comm (List.Perm.refl _)
  simp only [he, fixed]
  refine Eq.trans (congrArg (allocate q) (funext fun V =>
    allocate_append p r (fun U => extra ν z S n U V P N))) ?_
  exact allocate_avg (p ++ r) q (fun U V => extra ν z S n U V P N)

theorem full_eq (ν : State) (z : UnitFn) (S : Stack) (k : ℕ) (R : ℝ) (a : Stage) :
    full ν z S k R a = fun P N =>
      sample (replicate (2*(k+2)) (spot (remote R) a)) fun q =>
        sample (replicate 2 (spot 0 a)) fun p =>
          sample (replicate (2*k+2) (spot tip a)) fun r => fixed ν z S a.2 (p ++ r) q P N := by
  funext P N
  simp only [full, applyWord, fold_allocate, allocate_sample, allocate_fixed]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
