module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Stable

/-! Characterize the erased word by its span and vanishing exterior
tests. The resulting identity uses the same calibrated dual for every
turned packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Mark Mark.Book
open Critical (Spacing)

variable {κ : Type} [Fintype κ] {b : Book κ}
    {F : Frame κ} {L : Space ℝ →ₗ[ℝ] ℝ} {D : Module.End ℝ (κ → ℝ)}
    (he : F.ends = b.ends) (hd : ∀ y, gram F L (D y) = y) (hs : Similar L)
    (hc : Coherent b) {s : Spatial} (hg : ∀ x, L (spatial s x) = L x)

include hc hg

theorem test_turn (q : Sphere) {z : Space ℝ} (hz : b.test L q z = 0) :
    b.test L (rotate s q) (spatial s z) = 0 := by
  funext j
  obtain ⟨a,ha⟩ := hc.pull_rear s q j
  rw [test_apply,← spatial_cancel s (b.rear ℝ (rotate s q) j),← map_mul,hg,← ha,
    fill_apply,Finset.sum_mul,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_mul_assoc,map_smul,← test_apply,hz,Pi.zero_apply,smul_zero]

include he hd hs

theorem erase_turn (q : Sphere) (y : Space ℝ) :
    spatial s (b.erase L D q y) = b.erase L D (rotate s q) (spatial s y) := by
  refine erase_unique he hd hs _ _ _ (test_turn hc hg q (test_erase he hd hs q y)) ?_
  rw [← map_sub,erase_apply,sub_sub_cancel]
  exact hc.push_front s q _

theorem packet_turn (B : Spacing) (q : Sphere) (y : Space ℝ) (n : ℕ) :
    spatial s (b.packet L D B q y n) =
      b.packet L D B (rotate s q) (spatial s y) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [packet,packet,erase_turn he hd hs hc hg,ih]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
