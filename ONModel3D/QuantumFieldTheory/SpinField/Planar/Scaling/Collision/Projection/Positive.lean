module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Matrix.Endpoint

/-! The absolute-dose comparison uses the forward vector at both
endpoints. After normalization each coordinate has a strictly positive
limit. The signed vector only needs the common uniform bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection

open Filter Terminal.Matrix
open Collision.Evolution (size)
open scoped Topology

private theorem positive_of_limit {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    (hf : Tendsto f atTop (𝓝 v)) (h₁ : 0 < v.1) (h₂ : 0 < v.2) :
    ∀ᶠ T in atTop, positive (f T) :=
  (hf.fst_nhds.eventually_const_le h₁).and (hf.snd_nhds.eventually_const_le h₂)

theorem Proper.ready {k : ℕ} {s : ℝ} (hs : Proper k s) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ T : ℝ in atTop, 0 ≤ T ∧ positive (X s T) ∧ positive (Y s T true) ∧
      size (X s T) ≤ M ∧ ∀ p : Bool, size (Y s T p) ≤ M := by
  obtain ⟨M,hM,hb⟩ := hs.bounded
  have hp : 0 < plusCoeff s left := plusCoeff_pos hs.1 hs.2.1 (by norm_num : (-1 : ℝ) ≤ 1)
  have hm : 0 < (minusCoeff s left)⁻¹ := inv_pos.mpr (minusCoeff_pos hs.1 hs.2.1 le_rfl)
  have hx := positive_of_limit hs.tendsto_X zero_lt_one hs.1
  have hy := positive_of_limit hs.forward_limit (mul_pos hm (mul_pos hp zero_lt_one))
    (mul_pos hm (mul_pos hp (inv_pos.mpr hs.1)))
  exact ⟨M,hM,(eventually_ge_atTop 0).and (hx.and (hy.and hb))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection
