module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Definition

/-! Expand the finite sums defining the two magnetic words, one slot at
a time. Real linearity holds on both signs, so signed weights are allowed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Replica.Free (Dose)
open Collision.Ring (spinUnit)
open Removal (Test spin value value_left value_right value_spin)

private theorem smear_apply (w : Dose) (f : Test → ℝ)
    (hf : ∀ (u v : Test) (a b : ℝ), f (a • u + b • v) = a * f u + b * f v) :
    f (smear w) = sum w (fun i => f (spin i)) := by
  unfold smear sum
  induction w.support using Finset.induction_on with
  | empty =>
    have hz : (0 : ℝ) • (0 : Test) = 0 := by ext σ; simp
    simpa [hz] using hf 0 0 0 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    simpa only [one_smul, one_mul] using hf (spin i) (∑ j ∈ s, w j • spin j) (w i) 1

private theorem sample_apply (P : List Dose) (f : List Test → ℝ)
    (hf : ∀ (s t : List Test) (u v : Test) (a b : ℝ),
      f (s ++ (a • u + b • v) :: t) = a * f (s ++ u :: t) + b * f (s ++ v :: t)) :
    f (P.map smear) = sample P (fun p => f (p.map spin)) := by
  induction P generalizing f with
  | nil => rfl
  | cons w P ih =>
    rw [List.map_cons, sample]
    refine (smear_apply w (fun u => f (u :: P.map smear)) (hf [] _)).trans ?_
    apply congrArg (sum w)
    funext i
    exact ih (fun l => f (spin i :: l)) (fun s => hf (spin i :: s))

theorem lattice_sample (ν : State) (P N : List Dose) :
    (lattice ν P N).re = sample P (fun p => sample N (fun q => (siteMoment ν p q).re)) := by
  refine (sample_apply P (fun l => (value ν l (N.map smear)).re) ?_).trans ?_
  · intro s t u v a b
    rw [value_left, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  apply congrArg (sample P)
  funext p
  refine (sample_apply N (fun l => (value ν (p.map spin) l).re) ?_).trans ?_
  · intro s t u v a b
    rw [value_right, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  simp only [value_spin]

theorem smear_atom (i : Site) : smear (atom i) = spin i := by
  simp [smear, atom]

theorem table_re (ν : State) (z : UnitFn) (n : ℕ) (P N : List Dose) :
    (table ν z n P N).re = spinUnit z n ^ (P.length + N.length) * (lattice ν P N).re := by
  simp only [table, Stable.scaled, Complex.re_ofReal_mul, List.map_const', List.prod_replicate,
    pow_add]

theorem table_atom (ν : State) (z : UnitFn) (n : ℕ) (p q : List Site) :
    (table ν z n (p.map atom) (q.map atom)).re = site ν z n p q := by
  simp only [table_re, lattice, List.length_map, List.map_map, show smear ∘ atom = spin from
    funext smear_atom, value_spin, site]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
