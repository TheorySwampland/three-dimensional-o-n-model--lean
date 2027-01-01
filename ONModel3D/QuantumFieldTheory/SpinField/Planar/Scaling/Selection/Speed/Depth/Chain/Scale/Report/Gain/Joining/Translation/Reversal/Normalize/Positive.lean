module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Sum

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Uniform positivity for the true empty source. The reading and operation may both vary with the real parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open UniqueCFT.Report (Law)
open Real (exp)

variable {κ : Type}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {δ : ℝ}

theorem vacuum_radius (B C : ℝ) (n : ℕ) :
    ∀ᶠ t : ℝ in 𝓝 0, exp (C * |t|) ≤ 3/2 ∧
      Initial.variation B (C * |t|) n < 1/2 := by
  have he : Tendsto (fun t : ℝ => exp (C * |t|)) (𝓝 0) (𝓝 1) := by
    simpa using (show Continuous (fun t : ℝ => exp (C * |t|)) by fun_prop).tendsto 0
  have hv : Tendsto (fun t : ℝ => Initial.variation B (C * |t|) n) (𝓝 0) (𝓝 0) := by
    simpa [Initial.variation] using
      (show Continuous (fun t : ℝ => Initial.variation B (C * |t|) n)
        by unfold Initial.variation; fun_prop).tendsto 0
  exact ((he.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 3/2))).mono fun _ h => h.le).and
    (hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))

theorem vacuum_positive (F : Frame κ) (W : Type) [MeasurableSpace W]
    (η θ : Wide) (B : ℝ) (X : Finset Site) (hq : Base μ Q q δ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ (D : Record F W η θ B X) (T : Reading W) (w : W) (c : ℝ),
      D.Decoupled T c μ Q (fun _ => 1) → D.used w = 0 → D.graph w = empty →
      1/2 < series T θ (vacuum θ w) t := by
  filter_upwards [vacuum_radius (ceiling θ) (2*charge B δ η θ) X.card]
    with t ht D T w c h hw he
  have hb := h.change hq (fun _ => ⟨zero_le_one,le_rfl⟩) le_rfl ht.1 le_rfl hw he
  rw [Law.mean_const,Real.one_rpow,mul_one] at hb
  linarith only [neg_le_abs (series T θ (vacuum θ w) t - 1),hb,ht.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
