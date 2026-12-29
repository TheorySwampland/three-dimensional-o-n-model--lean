module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen.Chain
import Mathlib.Tactic.Linarith

/-! Place the two child comparisons and the middle comparison
inside one gap. Each direction uses at most three child errors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {β X M ε : ℝ} {ν : ProbabilityMeasure Ω} {Y L R : Ramp.Panel}
    {r : ℕ} {d : Ramp.Rate}

open Finset

theorem combine {δ ρ : ℝ} (g : Ramp.Gap 0 r ∅)
    (hL : Both ν X L g.left.P g.left.Q δ)
    (hR : Both ν X R g.right.P g.right.Q δ)
    (h₁ : ByPanel ν X Y L R ρ) (h₂ : ByPanel ν X Y R L ρ)
    (hl : L.support ⊆ g.left.band) (hr : R.support ⊆ g.right.band)
    (hy : Y.support ⊆ g.middle) (he : 3*δ+ρ ≤ ε) : Both ν X Y g.P g.Q ε := by
  have ha : g.middle ∪ g.left.band ⊆ g.right.P := by simpa using g.near
  have hb : g.middle ∪ g.Q ⊆ g.left.Q := by simpa using g.far
  have hp : g.P ⊆ g.right.P := by
    simp only [Ramp.Gap.right,sdiff_empty]
    exact g.inside.trans (Ramp.ball_mono (g.first.le.trans g.second.le))
  have hx : g.right.band ⊆ g.left.Q := by
    simp only [Ramp.Gap.left,Ramp.Gap.right,Ramp.Gap.band,sdiff_empty]
    exact (sdiff_subset_sdiff (Subset.refl _) (Ramp.ball_mono g.second.le)).trans
      subset_union_right
  exact ⟨chain hL.2 hR.1 h₁ hp (hr.trans hx) (hy.trans (subset_union_left.trans hb)) he,
    chain hR.1 hL.2 h₂ (subset_union_right.trans hb)
      (hl.trans (subset_union_right.trans ha)) (hy.trans (subset_union_left.trans ha)) he⟩

theorem account {N Z : ℝ} {g : Ramp.Gap 0 r ∅} (h : Ramp.Ready d r g.width N)
    (hl : N^2 ≤ Z) :
    3 * d.limit Z + d.limit N / 8 ≤ d.limit N := by
  have ht : 0 < N ^ d.α := by linarith [h.power]
  have ha : d.limit Z ≤ 1024 * d.C ^ 2 / (4 * N ^ d.α) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (h.growth hl)
  have hb : 0 ≤ d.limit N := by unfold Ramp.Rate.limit; positivity
  have hc : 1024 * d.C ^ 2 / (4 * N ^ d.α) = d.limit N / 4 := by
    unfold Ramp.Rate.limit
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen
