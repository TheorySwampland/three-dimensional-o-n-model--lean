module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.ComplexAnalytic
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIComplexSemigroupContraction

/-! The sharp complex time bound used between successive insertions.
As in the fixed OS II complex semigroup argument, the real-axis
semigroup and adjoint identities extend by holomorphic uniqueness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction

open OSReconstruction
open scoped InnerProductSpace ComplexConjugate

private theorem op_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (F G : ℂ → H →L[ℂ] H)
    (hf : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    (hg : DifferentiableOn ℂ G {z : ℂ | 0 < z.re})
    (hr : ∀ t : ℝ, 0 < t → F t = G t) (z : ℂ) (hz : 0 < z.re) : F z = G z := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  let L := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H y)
  exact eqOn_rightHalfPlane_of_positiveReal (L ∘ F) (L ∘ G)
    (L.differentiable.comp_differentiableOn hf) (L.differentiable.comp_differentiableOn hg)
    (fun t ht => congrArg L (hr t ht)) hz

namespace ReflectedSpace

variable {N : ℕ+} {P : Region} {R : Mirror} {M : MomentFamily N}
  (h : ReflectedSpace M R P) (n : Normal R P)

theorem complexTime_star (z : ℂ) (hz : 0 < z.re) :
    star (h.complexTime n z) = h.complexTime n (conj z) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  refine eqOn_rightHalfPlane_of_positiveReal (fun w => ⟪h.complexTime n (conj w) x,y⟫_ℂ)
    (fun w => ⟪x,h.complexTime n w y⟫_ℂ) ?_ (h.differentiable_complexTime_inner n x y) ?_ hz
  · intro w hw
    have hd := (h.differentiable_complexTime_inner n y x).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show 0 < (conj w).re by exact hw))
    simpa only [Function.comp_def,starRingEnd_self_apply,inner_conj_symm] using
      hd.conj_conj.differentiableWithinAt
  · intro t ht
    rw [Complex.conj_ofReal,h.complexTime_real n _ ht]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (h.time_selfAdjoint n _ ht.le)) x y

theorem complexTime_add (z w : ℂ) (hz : 0 < z.re) (hw : 0 < w.re) :
    h.complexTime n (z+w) = h.complexTime n z * h.complexTime n w := by
  have hd := h.differentiable_complexTime n
  refine op_identity (fun v => h.complexTime n (v+w))
    (fun v => h.complexTime n v * h.complexTime n w) ?_ (hd.mul (differentiableOn_const _)) ?_ z hz
  · exact hd.comp (differentiableOn_id.add_const w)
      (fun _ hv => add_pos hv hw)
  intro s hs
  refine op_identity (fun v => h.complexTime n (s+v))
    (fun v => h.complexTime n s * h.complexTime n v) ?_ ((differentiableOn_const _).mul hd) ?_ w hw
  · exact hd.comp (differentiableOn_id.const_add (s : ℂ))
      (fun _ hv => add_pos hs hv)
  intro t ht
  rw [← Complex.ofReal_add,h.complexTime_real n _ (add_pos hs ht),
    h.complexTime_real n _ hs,h.complexTime_real n _ ht]
  exact h.time_add n s t hs.le ht.le

theorem complexTime_contractive (z : ℂ) (hz : 0 < z.re) : ‖h.complexTime n z‖ ≤ 1 := by
  have hsum : conj z + z = ((z.re + z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp
  have ht : ‖h.complexTime n z‖ * ‖h.complexTime n z‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self,h.complexTime_star n _ hz,
      ← h.complexTime_add n _ _ (show 0 < (conj z).re from hz) hz,hsum,
      h.complexTime_real n _ (add_pos hz hz)]
    exact h.time_norm_le n _ _
  nlinarith [norm_nonneg (h.complexTime n z)]

end ReflectedSpace
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
end
