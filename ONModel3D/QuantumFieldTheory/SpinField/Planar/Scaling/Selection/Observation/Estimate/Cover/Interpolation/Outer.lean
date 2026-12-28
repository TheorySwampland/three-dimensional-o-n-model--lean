module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Edge
import Mathlib.Tactic.Linarith

/-! The interpolated potential vanishes in a neighborhood of the
outer eighth, including the inner face of that collar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

variable {M : ℕ} {f : Site → ℝ}

theorem padding (hM : 128 ≤ M) (hf : ∀ y ∉ box (3*M/4), f y = 0) :
    ∀ y ∉ box (M-9), f y = 0 :=
  fun y hy => hf y fun h => hy (mem_box_norm.mpr ((mem_box_norm.mp h).trans
    (Nat.cast_le.mpr (by omega : 3*M/4 ≤ M-9))))

theorem outer (a : Spacing) (hM : 128 ≤ M) (hf : ∀ y ∉ box (3*M/4), f y = 0)
    (p : Point 2) (hp : a.val * (7*M/8:ℝ) ≤ ‖p‖) :
    ⇑(extend a M f) =ᶠ[𝓝 p] fun _ => 0 := by
  apply notMem_tsupport_iff_eventuallyEq.mp
  let N := 3*M/4 + 9
  have hn : N ≤ M := by unfold N; omega
  have ht : ∀ y ∉ box (N-9), f y = 0 := by
    simpa only [N,Nat.add_sub_cancel] using hf
  have hr : (N:ℝ) + 1 < 7*M/8 := by
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 8)]
    exact_mod_cast (show (N+1)*8 < 7*M by unfold N; omega)
  rw [← extend_eq a (by unfold N; omega : 9 ≤ N) ht hn]
  intro he
  have hu := extend_support a N f he
  rw [Metric.mem_closedBall,dist_zero_right] at hu
  exact (mul_lt_mul_of_pos_left hr a.property).not_ge (hp.trans hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
