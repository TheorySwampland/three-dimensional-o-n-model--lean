module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Exhaust
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entropy

/-!
# One axis window and a fixed future tip

A single angular upper bound at each past tip is used for the whole
word space. Subtracting the intrinsic generator and exhausting the
cone yields all translated polar vectors for almost every future tip.
No modular operator on the limiting ambient cone is required.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Axis

open UniqueCFT.Modular UniqueCFT.Modular.Logarithm Set MeasureTheory Filter
open scoped Topology ENNReal Real

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {V : H →ₗᵢ[ℂ] E} {x : H}

private theorem defect_bound {S : StandardSubspace H} {T : StandardSubspace E}
    (hu : ∀ z ∈ S.toClosedSubmodule, V z ∈ T.toClosedSubmodule)
    (hi : IntegrableOn (gap S x) (Ioi 0)) (hj : IntegrableOn (gap T (V x)) (Ioi 0))
    {B F : ℝ} (hB : entropy S x / (2 * π) = B)
    (hF : entropy T (V x) / (2 * π) ≤ F) :
    B ≤ F ∧ defect V S.toClosedSubmodule T.toClosedSubmodule x ≤
      ENNReal.ofReal (2 * π) * ENNReal.ofReal (F - B) := by
  have hle : entropy S x ≤ entropy T (V x) := by
    refine integral_mono_ae hi hj ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply sub_nonneg.mp
    rw [graph_difference V hu x ht]
    exact add_nonneg (mul_nonneg (le_of_lt ht) (sq_nonneg _)) (sq_nonneg _)
  have hp : 0 < 2 * π := by positivity
  rw [← hB, defect_eq_entropy hu hi hj, ← ENNReal.ofReal_mul hp.le]
  refine ⟨(div_le_div_of_nonneg_right hle hp.le).trans hF, ENNReal.ofReal_le_ofReal ?_⟩
  rw [mul_sub, mul_div_cancel₀ _ hp.ne']
  exact sub_le_sub ((div_le_iff₀' hp).mp hF) le_rfl

variable {a : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {Y e d c : ℝ}
    {A : ℕ → ℝ → StandardSubspace H} {B : ℕ → ℝ → StandardSubspace E}
    {K : ℝ → StandardSubspace H} {L : ℝ → ClosedSubmodule ℝ E}

/-- The affine formula and the angular caps are required only for the
one common source x. The ambient reading F may be a larger physical
reading which dominates the magnetic logarithm. -/
theorem polar_of_angle (ha : Tendsto a atTop atTop)
    (hu : ∀ n b, Y < b → ∀ z ∈ (A n b).toClosedSubmodule, V z ∈ (B n b).toClosedSubmodule)
    (hi : ∀ n b, Y < b → IntegrableOn (gap (A n b) x) (Ioi 0))
    (hj : ∀ n b, Y < b → IntegrableOn (gap (B n b) (V x)) (Ioi 0))
    (hA : ∀ n b, Y < b → entropy (A n b) x / (2 * π) = baseline e d c (a n) b)
    (hB : ∀ n b, Y < b → entropy (B n b) (V x) / (2 * π) ≤ F n b)
    (hf : ∀ n, Rigid.Smearing (fun u => F n (u - a n)) (a n + Y) e)
    (hK : ∀ b, Y < b → Exhausts (fun n => (A n b).toClosedSubmodule) (K b).toClosedSubmodule)
    (hL : ∀ b, Y < b → Exhausts (fun n => (B n b).toClosedSubmodule) (L b))
    (hx : ∀ b, Y < b → x ∈ (K b).toClosedSubmodule) :
    ∀ᵐ b ∂volume.restrict (Ioi Y), ∀ s : ℝ, V (polar (K b) (motion (K b) s x)) ∈ (L b).symplComp := by
  have hbound (n : ℕ) (b : ℝ) (hb : Y < b) := defect_bound (hu n b hb)
    (hi n b hb) (hj n b hb) (hA n b hb) (hB n b hb)
  have hz := angle_zero ha hf (fun n b hb => (hbound n b hb).1)
  filter_upwards [hz, ae_restrict_mem measurableSet_Ioi] with b hb hy
  have hk := hK b hy
  have hl := hL b hy
  refine polar_orbit_of_zero (hk.maps hl (V := V) (fun n => hu n b hy)) (hx b hy) ?_
  apply nonpos_iff_eq_zero.mp
  have hle := (hk.defect_le hl V x).trans
    (liminf_le_liminf (Eventually.of_forall fun n => (hbound n b hy).2))
  rwa [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top, hb, mul_zero] at hle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Axis
end
