module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Scale
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.BochnerBasic
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SpatialShift

/-! In the lattice covariance, use the displacement as the outer
summation variable. Compact support makes the pair sum finite before
the change of variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open MeasureTheory
open Critical (RealTest)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

private theorem sum_displacement (S T : Finset Site) (F : Site → Site → ℝ)
    (h : ∀ x y : Site, (x,y) ∉ S ×ˢ T → F x y = 0) :
    (∑ x ∈ S, ∑ y ∈ T, F x y) = ∑' z : Site, ∑' x : Site, F x (x + z) := by
  let A (p : Site × Site) := F p.1 p.2
  let e := (Equiv.prodComm Site Site).trans ((Equiv.refl Site).prodShear Equiv.addLeft)
  have hz (p : Site × Site) (hp : p ∉ S ×ˢ T) : A p = 0 := h p.1 p.2 hp
  have hs : Summable (A ∘ e) := e.summable_iff.mpr (summable_of_ne_finset_zero hz)
  calc
    _ = ∑ p ∈ S ×ˢ T, A p := (Finset.sum_product S T A).symm
    _ = ∑' p, A p := (tsum_eq_sum hz).symm
    _ = ∑' p, A (e p) := (e.tsum_eq A).symm
    _ = _ := hs.tsum_prod

private theorem integral_pair_sum (ht : IsTranslationInvariant ν) (A : C(Spin N,ℝ))
    (S T : Finset Site) (c d : Site → ℝ) :
    (∫ σ, (∑ x ∈ S, c x * A (σ x)) * (∑ y ∈ T, d y * A (σ y)) ∂ν.toMeasure) =
      ∑ x ∈ S, ∑ y ∈ T, c x * d y * Spectral.corr ν A (y - x) := by
  have hi (x y : Site) : Integrable (fun σ => c x * d y * (A (σ x) * A (σ y))) ν.toMeasure :=
    (((A.continuous.comp (continuous_apply x)).mul
      (A.continuous.comp (continuous_apply y))).integrable_of_hasCompactSupport
        (.of_compactSpace _)).const_mul _
  have he (σ : SpinConfiguration N) : (∑ x ∈ S, c x * A (σ x)) * (∑ y ∈ T, d y * A (σ y)) =
      ∑ x ∈ S, ∑ y ∈ T, c x * d y * (A (σ x) * A (σ y)) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => mul_mul_mul_comm _ _ _ _
  simp only [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => hi x y)]
  simp only [integral_const_mul,Spectral.corr_shift ht]

theorem fluctuation_pair_discrete (ht : IsTranslationInvariant ν) (b : SpinSpace N)
    (R : Scale) (f g : RealTest) (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    (∫ σ, fluctuation (magnetization ν) R σ (directionTest b f) *
      fluctuation (magnetization ν) R σ (directionTest b g) ∂ν.toMeasure) =
      R.val⁻¹ ^ 5 * ∑' z : Site, ∑' x : Site, f (samplePoint R x) *
        g (samplePoint R x + samplePoint R z) * Spectral.corr ν (Spectral.probe ν b) z := by
  let S := (compactSample R f hf).support
  let T := (compactSample R g hg).support
  let F (x y : Site) := f (samplePoint R x) * g (samplePoint R y) *
    Spectral.corr ν (Spectral.probe ν b) (y - x)
  have hz (x y : Site) (h : (x,y) ∉ S ×ˢ T) : F x y = 0 := by
    unfold F
    by_cases hx : x ∈ S
    · have hy : y ∉ T := fun hy => h (Finset.mem_product.mpr ⟨hx,hy⟩)
      rw [← compactSample_apply R g hg y,Finsupp.notMem_support_iff.mp hy,mul_zero,zero_mul]
    · rw [← compactSample_apply R f hf x,Finsupp.notMem_support_iff.mp hx,zero_mul,zero_mul]
  have hc (u v : ℝ) : R.val ^ (-(5 : ℝ)/2) * u * (R.val ^ (-(5 : ℝ)/2) * v) =
      R.val⁻¹ ^ 5 * (u * v) := by
    rw [mul_mul_mul_comm,← sq,← Real.rpow_mul_natCast R.property.le,
      show -(5 : ℝ)/2 * ((2 : ℕ) : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg R.property.le,Real.rpow_natCast,inv_pow]
  simp only [Spectral.fluctuation_direction_eq_sum ν b R f hf,
    Spectral.fluctuation_direction_eq_sum ν b R g hg,hc,integral_const_mul]
  rw [integral_pair_sum ht]
  refine congrArg (R.val⁻¹ ^ 5 * ·) ((sum_displacement S T F hz).trans ?_)
  simp only [F,samplePoint_add,add_sub_cancel_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
