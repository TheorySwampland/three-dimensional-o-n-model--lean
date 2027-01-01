module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Orbit

/-! Conjugate the weight so that pairing in the first slot yields
the original scalar kernel. The truncated and complete averages use
negative physical modular time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter MeasureTheory Set
open Complex (I)
open Real (exp)
open scoped Topology Real ComplexConjugate

variable {n : ℕ} {z w : ℂ} {s t L : ℝ}
open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {x y v : H}

def whole (S : StandardSubspace H) (n : ℕ) (z : ℂ) (x : H) :=
  ∫ t : ℝ, conj (weight n z t) • unitary S (-t) x

def cut (S : StandardSubspace H) (n : ℕ) (z : ℂ) (L : ℝ) (x : H) :=
  ∫ t in Icc (-L) L, conj (weight n z t) • unitary S (-t) x

theorem integrable (S : StandardSubspace H) (n : ℕ) (z : ℂ) (x : H) :
    Integrable fun t => conj (weight n z t) • unitary S (-t) x := by
  have hc : Continuous (fun t : ℝ => unitary S (-t) x) :=
    (motion_continuous S x).comp continuous_neg
  refine ((integrable_weight n z).norm.mul_const ‖x‖).mono'
    ((Complex.continuous_conj.comp (continuous_weight n z)).smul hc).aestronglyMeasurable (.of_forall fun t => ?_)
  rw [norm_smul,Complex.norm_conj,LinearIsometryEquiv.norm_map]

theorem cut_inner (S : StandardSubspace H) (n : ℕ) (z : ℂ) (L : ℝ) (x v : H) :
    ⟪cut S n z L x,v⟫_ℂ =
      ∫ t in Icc (-L) L, weight n z t * ⟪unitary S (-t) x,v⟫_ℂ := by
  have hi := (integrable S n z x).integrableOn (s := Icc (-L) L)
  rw [← inner_conj_symm]
  change conj ((innerSL ℂ v) (∫ t in Icc (-L) L, conj (weight n z t) • unitary S (-t) x)) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ hi,← integral_conj]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change conj ⟪v,conj (weight n z t) • unitary S (-t) x⟫_ℂ = _
  rw [inner_smul_right,map_mul,starRingEnd_self_apply,inner_conj_symm]

theorem whole_norm (S : StandardSubspace H) (n : ℕ) (z : ℂ) (x : H) :
    ‖whole S n z x‖ ≤ mass n z * ‖x‖ := by
  rw [mass,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrable_density n z).mul_const ‖x‖)
    (.of_forall fun t => ?_)
  rw [norm_smul,Complex.norm_conj,LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (bound n z t) (norm_nonneg _)

theorem whole_sub (S : StandardSubspace H) (n : ℕ) (z : ℂ) (x y : H) :
    ‖whole S n z x-whole S n z y‖ ≤ mass n z * ‖x-y‖ := by
  have he : whole S n z x-whole S n z y = whole S n z (x-y) := by
    unfold whole
    rw [← integral_sub (integrable S n z x) (integrable S n z y)]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [map_sub,smul_sub]
  rw [he]
  exact whole_norm _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
