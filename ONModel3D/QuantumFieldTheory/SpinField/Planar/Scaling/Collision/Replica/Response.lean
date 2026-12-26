module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Positive
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Payment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Tilt

/-! First-order signed response from xy-cft/endpoint/finite.md.
The finite estimate combines deletion, the Gram inequality and the
three-sample tail bound before taking any limit. The positive cost keeps
the cancellation of the square of the original short edge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)
  (v : I → ℝ) (p n : List I)

theorem block_one : block g v p n 1 =
    observed g v (p.map (Prod.mk true)) (n.map (Prod.mk true)) := by
  simp only [block, Pi.one_apply, mul_one, observed]

theorem block_nonneg : 0 ≤ block g v p n 1 := by
  rw [block_one]
  exact observed_nonneg ..

theorem block_add {F G : Sample I → ℝ} (hF : Continuous F) (hG : Continuous G) :
    block g v p n (fun s => F s + G s) = block g v p n F + block g v p n G := by
  simp only [block, mul_add]
  exact mean_add g (((continuous_word continuous_folded _ _).mul (continuous_tilt v)).mul hF)
    (((continuous_word continuous_folded _ _).mul (continuous_tilt v)).mul hG)

theorem block_const_mul (c : ℝ) (F : Sample I → ℝ) :
    block g v p n (fun s => c * F s) = c * block g v p n F := by
  unfold block
  simp_rw [mul_left_comm _ c, mean_const_mul]

theorem block_const (c : ℝ) : block g v p n (fun _ => c) = c * block g v p n 1 := by
  simpa only [Pi.one_apply, mul_one] using block_const_mul g v p n c 1

theorem block_sum {J : Type} (s : Finset J) (F : J → Sample I → ℝ)
    (h : ∀ j ∈ s, Continuous (F j)) :
    block g v p n (fun z => ∑ j ∈ s, F j z) = ∑ j ∈ s, block g v p n (F j) := by
  simp only [block, Finset.mul_sum]
  exact mean_finsetSum g s _ fun j hj =>
    ((continuous_word continuous_folded _ _).mul (continuous_tilt v)).mul (h j hj)

theorem signed {w : I → ℝ} (hw : 0 ≤ w) (A : Finset (I × I)) {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) :
    |block g v p n (field w)| ≤ (K + (4*t)⁻¹) * block g v p n 1 +
      block g |v| p n (physicalCost g w A K t) := by
  let L := K + (4*t)⁻¹
  have h (ε : ℝ) (he : |ε| ≤ 1) :
      0 ≤ L * block g v p n 1 + ε * block g v p n (field w) +
        block g |v| p n (physicalCost g w A K t) := by
    rw [← block_const, ← block_const_mul, ← block_add g v p n (G := fun s => ε * field w s) continuous_const
      (continuous_const.mul (continuous_field w)),
      angle_block g v p n (fun s => L + ε * field w s) (fun u y => L + ε * probe w u y)
        (continuous_const.add (continuous_const.mul (continuous_field w)))
        (fun z => by rw [field_double]),
      angle_block g |v| p n (physicalCost g w A K t) (cost g w A K t) (continuous_physicalCost ..)
        (physicalCost_double g w A K t), ← mul_add]
    exact mul_nonneg (by positivity) (angle_compare g hw he (Smooth.cost ..)
      (pays g hw A hK ht) v _ _)
  rw [abs_le]
  unfold L at h
  constructor
  · linarith only [h 1 (by norm_num)]
  · linarith only [h (-1) (by norm_num)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
