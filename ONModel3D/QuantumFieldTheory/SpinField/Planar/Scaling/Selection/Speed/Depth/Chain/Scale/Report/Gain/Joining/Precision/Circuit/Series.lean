module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Labelled
public import Mathlib.Analysis.Normed.Group.Tannery

/-! Uniform smallness of the stopped vectors passes through the initial labelled series on each support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Filter Network Network.Flow
open Acceleration.Start (Recipe)
open Precision.Seed (Inputs Registered Cost coeff)
open scoped Topology Classical

variable {V G E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} {f : Filter ι} {C : ℝ} {R : Recipe V G E} {P : Inputs V G}
    {k : ℕ} {cut : ℕ → Submodule ℝ G} {z : ℝ × V} {w : ι → ℝ × V}

theorem series_limit [CompleteSpace E] (hr : Registered R P k cut) (hc : Cost R P k C)
    (hw : Tendsto w f (𝓝 z)) (hs : ∀ᶠ j in f, Precision.Seed.factor C*‖w j‖ ≤ 1/2) :
    Tendsto (fun j => Precision.Seed.value R P (w j)) f (𝓝 (Precision.Seed.value R P z)) := by
  refine tendsto_tsum_of_dominated_convergence (f := fun j => coeff R P (w j)) (g := coeff R P z)
    hasSum_geometric_two.summable ?_ ?_
  · intro n
    exact ((Precision.Seed.series R P n).cont.tendsto _).comp
      (tendsto_pi_nhds.mpr fun _ => hw)
  refine hs.mono fun j hj n => (Precision.Seed.coeff_bound hr hc _ _).trans ?_
  exact pow_le_pow_left₀
    (mul_nonneg (Precision.Seed.factor_nonneg hc.operation.one) (norm_nonneg _)) hj n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
