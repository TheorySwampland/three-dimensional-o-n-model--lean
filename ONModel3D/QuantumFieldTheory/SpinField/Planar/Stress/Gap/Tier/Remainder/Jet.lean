module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Shift
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Taylor coefficients of two independent endpoint translations

Moving the two slots separately gives two commuting shifts at the
level of scalar entries. A single ball of convergence works for all
their derivatives, even when the translated primary space is infinite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

open scoped ENNReal

namespace Jet

abbrev Entries := ℕ → ℕ → Space → ℝ

structure System (f : Entries) (u v : Space) : Prop where
  analytic : ∀ i j z, z ≠ 0 → AnalyticAt ℝ (f i j) z
  first : ∀ i j z, z ≠ 0 → fderiv ℝ (f i j) z u = f (i+1) j z
  second : ∀ i j z, z ≠ 0 → fderiv ℝ (f i j) z v = f i (j+1) z

def Series (g : Space → ℝ) (z : Space) (r : ℝ≥0∞) : Prop :=
  ∃ p : FormalMultilinearSeries ℝ Space ℝ, HasFPowerSeriesOnBall g p z r

variable {u v z : Space} {r : ℝ≥0∞} {f : Entries} {g k : Space → ℝ}

theorem Series.deriv (h : Series g z r) (w : Space)
    (he : ∀ y ∈ Metric.eball z r, fderiv ℝ g y w = k y) : Series k z r := by
  obtain ⟨p,hp⟩ := h
  let L : (Space →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  exact ⟨_, (L.comp_hasFPowerSeriesOnBall hp.fderiv).congr fun y hy => he y hy⟩

theorem System.common_radius (h : System f u v) (hz : z ≠ 0) :
    ∃ r : ℝ≥0∞, 0 < r ∧ (∀ y ∈ Metric.eball z r, y ≠ 0) ∧
      ∀ i j, Series (f i j) z r := by
  obtain ⟨p,r,hp⟩ := h.analytic 0 0 z hz
  let R := min r (edist 0 z)
  have hR : 0 < R := lt_min hp.r_pos (edist_pos.mpr hz.symm)
  have he (y : Space) (hy : y ∈ Metric.eball z R) : y ≠ 0 := by
    rintro rfl
    exact (not_lt_of_ge (min_le_right r (edist 0 z))) (Metric.mem_eball.mp hy)
  refine ⟨R,hR,he,fun i j => ?_⟩
  induction j with
  | succ j ih => exact ih.deriv v fun y hy => h.second _ _ _ (he y hy)
  | zero =>
    induction i with
    | succ i ih => exact ih.deriv u fun y hy => h.first _ _ _ (he y hy)
    | zero => exact ⟨p,hp.mono hR (min_le_left _ _)⟩

theorem System.shift (h : System f u v) (i j : ℕ) : System (fun n m => f (i+n) (j+m)) u v := by
  refine ⟨fun _ _ => h.analytic _ _, fun n m y hy => ?_, fun n m y hy => ?_⟩
  · simpa only [Nat.add_assoc] using h.first (i+n) (j+m) y hy
  · simpa only [Nat.add_assoc] using h.second (i+n) (j+m) y hy

end Jet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
