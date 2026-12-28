module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.AxisChart
import Mathlib.Analysis.Complex.Schwarz

/-! The integer gaps realizing the prescribed real separation need
only converge to it. Schwarz's estimate removes that rounding error
before taking a bounded holomorphic limit. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Axis

open Metric Filter Set
open ConstructiveQFT.Model.Ising3D.ScalingLimit (exists_holomorphic_limit_of_norm_le)
open scoped Topology

variable {G : ℕ → ℂ → ℂ} {K : ℝ} {f : ℝ → ℝ}

/-- Pass from moving lattice nodes to a common analytic extension. -/
theorem extension (hK : 0 ≤ K) (hd : ∀ n, DifferentiableOn ℂ (G n) half)
    (hb : ∀ n z, z ∈ half → ‖G n z‖ ≤ K)
    (he : ∀ x ∈ Icc (0:ℝ) 1, ∃ u : ℕ → ℂ, Tendsto u atTop (𝓝 (x:ℂ)) ∧
      Tendsto (fun n => G n (u n)) atTop (𝓝 (f x : ℂ))) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F half ∧ (∀ z ∈ half, ‖F z‖ ≤ K) ∧
      ∀ x ∈ Icc (0:ℝ) 1, F x = f x := by
  obtain ⟨F,hF,hB,hf⟩ := exists_holomorphic_limit_of_norm_le
    (l := (atTop : Filter ℕ)) opened hK hd hb
  refine ⟨F,hF,hB,fun x hx => hf _ (real_mem hx.1) ?_⟩
  obtain ⟨u,hu,hl⟩ := he x hx
  have hε : 0 < (1/4:ℝ) := by norm_num
  have hi := (ball_subset_closedBall.trans (ball_subset hx.1))
  have hu' := (tendsto_iff_dist_tendsto_zero.mp hu).const_mul (2*K/(1/4))
  have hl' := hu'.add (tendsto_iff_dist_tendsto_zero.mp hl)
  rw [mul_zero,add_zero] at hl'
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hl')
  filter_upwards [hu.eventually (ball_mem_nhds _ hε)] with n hn
  refine (dist_triangle _ (G n (u n)) _).trans (add_le_add ?_ le_rfl)
  rw [dist_comm]
  refine Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hd n).mono hi) ?_ hn
  intro z hz
  rw [mem_closedBall,dist_eq_norm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb n z (hi hz)) (hb n _ (real_mem hx.1)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Axis
