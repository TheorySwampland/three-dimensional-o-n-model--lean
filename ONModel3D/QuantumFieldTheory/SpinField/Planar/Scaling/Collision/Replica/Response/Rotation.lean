module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Rotation.Swap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Base
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Derivative
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Propagate

/-! Hold the upper radius fixed when interchanging the two components.
At smaller radii the shifted probe has absolute value bounded by the new
loss after angular averaging. This permits propagation with the same
payment at every stage. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram

variable {I E : Type} [Fintype I] {w r s : I → ℝ}

theorem loss_nonneg (hw : 0 ≤ w) (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 ≤ loss w r :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i) (sub_nonneg.mpr (pow_le_one₀ (h0 i) (h1 i)))

theorem loss_antitone (hw : 0 ≤ w) (hs : 0 ≤ s) (hsr : s ≤ r) :
    loss w r ≤ loss w s :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_left (pow_le_pow_left₀ (hs i) (hsr i) 2) 1) (hw i)

private theorem shifted_lower {K ε : ℝ} (hw : 0 ≤ w) (he : |ε| ≤ 1)
    (h1 : r ≤ 1) (hs : 0 ≤ s) (hsr : s ≤ r) :
    0 ≤ K - ε * (2 * loss w r) - (-ε) * loss w s + max 0 (loss w s - K) := by
  have h0 := loss_nonneg hw (hs.trans hsr) h1
  have hm := loss_antitone hw hs hsr
  have hb : |loss w s - 2 * loss w r| ≤ loss w s := abs_le.mpr ⟨by linarith, by linarith⟩
  have hl : -loss w s ≤ ε * (loss w s - 2 * loss w r) := by
    apply neg_le_of_abs_le
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) he).trans hb
  linarith only [hl, le_max_right (0 : ℝ) (loss w s - K)]

/-- Rotate the inactive list to the active component, then propagate the
sum of the shifted reward and the payment from the empty word. -/
theorem rotation [Fintype E] (g : Graph I E) {w : I → ℝ} {K ε : ℝ} {P : Test I}
    (hw : 0 ≤ w) (he : |ε| ≤ 1) (hP : Smooth P) (hp : Pays g w P K)
    (r : I → ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (p : XY.Charge I) (X : List I) :
    0 ≤ scan g (reward w K ε X) r p [] + scan g P r p X := by
  classical
  have hQ := Smooth.reward w (K - ε * (2 * loss w r)) (-ε) []
  rw [scan_swap, ← scan_add g hQ.1 hP.1]
  refine (propagates g (hQ.add hP)).nonneg h0 h1 ?_ p X
  intro s hs hsr q
  rw [scan_add g hQ.1 hP.1, scan_reward_nil, scan_probe g w s q]
  have hb := mul_nonneg (shifted_lower (K := K) hw he h1 hs hsr) (scan_one_nonneg g hs q)
  linarith only [hb, hp s hs (hsr.trans h1) q]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
