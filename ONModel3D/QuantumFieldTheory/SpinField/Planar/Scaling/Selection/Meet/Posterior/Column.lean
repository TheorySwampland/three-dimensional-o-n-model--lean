module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Agree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Modulo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Bound
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Mathlib.Tactic.Abel

/-! The fixed detector on the real readings yields a moving letter
column, including its zeroth order part. One construction feeds the
stationary and the adjacent-visit estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior

open Asymptotics Real Filter Finset
open scoped Topology

open Green Resolvent Trajectory

variable {ι E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ι} {a : ι → ℝ} {b : Base ι E F}
    {r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F))} {D : F →L[ℝ] X}
    {v : ι → ℤ → E} {p : ι → ℤ → F} {y : ι → X}

def reading (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (D : F →L[ℝ] X) :=
  D.comp (ContinuousLinearMap.snd ℝ E F)

namespace Base

/-- The column contains the actual zeroth-order reading, which can
vary with the layer even when the displacement is zero. -/
def column (b : Base ι E F) (D : F →L[ℝ] X)
    (r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F))) (i : ℤ) (s : ι) :=
  constFormalMultilinearSeries ℝ X (D (b.law s i)) +
    (reading E D).compFormalMultilinearSeries (layer (r s) i)

def drift (b : Base ι E F) (D : F →L[ℝ] X)
    (r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F))) :=
  b.column D r 1 - b.column D r 0

theorem column_jet (b : Base ι E F) (D : F →L[ℝ] X)
    (r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F))) (i : ℤ) (m : ℕ)
    (y : ι → X) (s : ι) :
    jet (b.column D r i) m y s = D (b.law s i) + reading E D (jet r m y s i) := by
  change _ = D (b.law s i) + reading E D (atLayer (E × F) i (jet r m y s))
  simp only [jet_eq_sum,term,column,FormalMultilinearSeries.add_apply,_root_.add_apply,
    sum_add_distrib,layer,ContinuousLinearMap.compFormalMultilinearSeries_apply',map_sum]
  congr 1
  rw [sum_range_succ']
  simp only [constFormalMultilinearSeries_apply_succ,_root_.zero_apply,sum_const_zero,zero_add]
  rfl

theorem column_bound (hQ : Mild l b.law) (hr : Growth l (fun s => layer (r s)))
    (D : F →L[ℝ] X) (i : ℤ) : BoundedCoeff l (b.column D r i) := by
  have hc : BoundedCoeff l (fun s => constFormalMultilinearSeries ℝ X (D (b.law s i))) := by
    intro k
    cases k with
    | zero =>
      have he := (D.isBigO_comp _ l).trans (hQ.fixed i)
      refine (IsBigO.of_norm_le fun s => ?_).trans he.norm_left
      exact (ContinuousMultilinearMap.curry0_norm
        (constFormalMultilinearSeries ℝ X (D (b.law s i)) 0)).symm.le
    | succ k =>
      simp only [constFormalMultilinearSeries_apply_succ]
      exact isBigO_zero _ _
  exact Path.Series.bounded_add hc (Path.Series.bounded_linear (reading E D) (hr.fixed i))

theorem drift_bound (hQ : Mild l b.law) (hr : Growth l (fun s => layer (r s)))
    (D : F →L[ℝ] X) : BoundedCoeff l (b.drift D r) :=
  Path.Series.bounded_sub (column_bound hQ hr D 1) (column_bound hQ hr D 0)

theorem drift_origin (b : Base ι E F) (D : F →L[ℝ] X) (hr : ∀ s, r s 0 = 0) (s : ι) :
    Path.origin (b.drift D r s) = D (b.law s 1) - D (b.law s 0) := by
  simp only [Path.origin,drift,Pi.sub_apply,FormalMultilinearSeries.sub_apply,_root_.sub_apply,
    column,FormalMultilinearSeries.add_apply,_root_.add_apply,layer,
    ContinuousLinearMap.compFormalMultilinearSeries_apply',hr,_root_.zero_apply,
    map_zero,add_zero]
  rfl

/-- Real and formal equations for one second trajectory, compared
against the fixed expansion chosen on the first trajectory. -/
def Along (b : Base ι E F) (l : Filter ι) (a : ι → ℝ)
    (r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F)))
    (y : ι → X) (v : ι → ℤ → E) (p : ι → ℤ → F) : Prop :=
  System (E × F) (E × F) X X (Layers E F) (E × F) l a
    (deviation l a (b.state v p) r y)
    (defect l a b.currentRow b.nextRow (b.state v p) r y)

/-- The actual reading may be defined by clipping the likelihood on
the good set, in which case its value at a fixed cylinder differs
from the true expectation by an error of arbitrary order. -/
theorem Along.readout (h : b.Along l a r y v p) (ha : PositiveScale l a)
    {i : ℤ} {z : ι → X}
    (he : ∀ N : ℕ, (fun s => D (p s i) - z s) =O[l] fun s => a s ^ N) :
    Readout l y a z (b.column D r i) := by
  intro N
  filter_upwards [Trajectory.accurate ha h,eventually_ge_atTop N] with m hm hN
  have ht : (fun s => jet r m y s i - b.state v p s i) =O[l] fun s => a s ^ N := by
    refine ((hm (Position.fixed ha i)).neg_left.congr_left
      (fun _ => neg_sub _ _)).trans ?_
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [ha.pos,ha.zero.eventually_le_const zero_lt_one] with s hs hu
    rw [Real.norm_of_nonneg (pow_nonneg hs.le _)]
    exact pow_le_pow_of_le_one hs.le hu hN
  have hh := ((reading E D).isBigO_comp _ l).trans ht
  refine (hh.add (he N)).congr_left ?_
  intro s
  rw [column_jet,map_sub]
  change reading E D (jet r m y s i) - D (p s i - b.law s i) + (D (p s i) - z s) = _
  rw [map_sub]
  abel

theorem Along.mixed {α : Type*} {t : ι → α} {K : α → α} {Z : α → X}
    (h : b.Along l a r y v p) (ha : PositiveScale l a)
    (hs : ∀ᶠ s in l, K (t s) = t s)
    (h₀ : ∀ N : ℕ, (fun s => D (p s 0) - Z (t s)) =O[l] fun s => a s ^ N)
    (h₁ : ∀ N : ℕ, (fun s => D (p s 1) - Z (K (t s))) =O[l] fun s => a s ^ N) :
    Mixed l y a Z K t (b.drift D r) :=
  ⟨hs,_,_,h.readout ha h₀,h.readout ha h₁,Eventually.of_forall fun _ => rfl⟩

/-- On two moving visits the same columns give the adjacent step in
the translation argument, retaining the constant term. -/
theorem Along.adjacent {z₀ z₁ : ι → X}
    (h : b.Along l a r y v p) (ha : PositiveScale l a)
    (h₀ : ∀ N : ℕ, (fun s => D (p s 0) - z₀ s) =O[l] fun s => a s ^ N)
    (h₁ : ∀ N : ℕ, (fun s => D (p s 1) - z₁ s) =O[l] fun s => a s ^ N) :
    Path.Move.Agree l a (Path.Move.values (b.drift D r) (fun _ => y))
      (fun _ s => z₁ s - z₀ s) := by
  intro N
  filter_upwards [h.readout ha h₁ N,h.readout ha h₀ N] with m hm hn
  refine (hm.sub hn).congr_left ?_
  intro s
  rw [sub_sub_sub_comm]
  simp only [Path.Move.values,jet_eq_sum,term,drift,Pi.sub_apply,FormalMultilinearSeries.sub_apply,
    _root_.sub_apply,sum_sub_distrib]

end Base

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior
