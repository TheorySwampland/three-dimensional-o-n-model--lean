module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Square-integrable functions of an invertible code, for equivalent laws. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open MeasureTheory
open Planar.Recovery.Plane.Arm.Product (multiplier multiplier_ae)
open scoped ENNReal

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

/-- The square root of the density of the code law, read before coding. -/
private def root (ν : Measure Y) (κ : Measure Z) (φ : Y → Z) (y : Y) : ℝ :=
  Real.sqrt ((κ.rnDeriv (ν.map φ) (φ y)).toReal)

variable {ν : Measure Y} {κ : Measure Z} {φ : Y → Z}

private theorem measurable_root (hφ : Measurable φ) : Measurable (root ν κ φ) :=
  (((Measure.measurable_rnDeriv _ _).comp hφ).ennreal_toReal).sqrt

variable [IsFiniteMeasure ν] [IsFiniteMeasure κ]

private theorem root_pos (hφ : Measurable φ) (hca : ν.map φ ≪ κ) :
    ∀ᵐ y ∂ν, 0 < root ν κ φ y ∧ ENNReal.ofReal (root ν κ φ y ^ 2) = κ.rnDeriv (ν.map φ) (φ y) := by
  have h₁ := Measure.rnDeriv_lt_top κ (ν.map φ)
  have h₂ := Measure.rnDeriv_pos' hca
  filter_upwards [ae_of_ae_map hφ.aemeasurable h₁,ae_of_ae_map hφ.aemeasurable h₂] with y ht hp
  refine ⟨Real.sqrt_pos.mpr (ENNReal.toReal_pos hp.ne' ht.ne),?_⟩
  rw [root,Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal ht.ne]

private theorem norm_push (hφ : Measurable φ) (hac : κ ≪ ν.map φ) (hca : ν.map φ ≪ κ)
    {f : Z → ℂ} (hf : AEStronglyMeasurable f κ) :
    eLpNorm (fun y => (root ν κ φ y : ℂ) * f (φ y)) 2 ν = eLpNorm f 2 κ := by
  have hf' : AEStronglyMeasurable f (ν.map φ) := hf.mono_ac hca
  have hg : AEStronglyMeasurable (fun y => (root ν κ φ y : ℂ) * f (φ y)) ν :=
    (Complex.measurable_ofReal.comp (measurable_root hφ)).aestronglyMeasurable.mul (hf'.comp_measurable hφ)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  congr 1
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat]
  calc
    _ = ∫⁻ y, κ.rnDeriv (ν.map φ) (φ y) * ‖f (φ y)‖ₑ^2 ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [root_pos hφ hca] with y hy
      rw [eNorm_mul,mul_pow,← hy.2,← ofReal_norm (root ν κ φ y : ℂ),Complex.norm_real,
        Real.norm_of_nonneg hy.1.le,← ENNReal.ofReal_pow hy.1.le]
    _ = ∫⁻ z, κ.rnDeriv (ν.map φ) z * ‖f z‖ₑ^2 ∂(ν.map φ) := by
      refine (lintegral_map' (f := fun z => κ.rnDeriv (ν.map φ) z * ‖f z‖ₑ^2) ?_ hφ.aemeasurable).symm
      exact (Measure.measurable_rnDeriv _ _).aemeasurable.mul (hf'.eNorm.pow_const 2)
    _ = _ := lintegral_rnDeriv_mul hac (hf'.eNorm.pow_const 2)

private theorem push_memLp (hφ : Measurable φ) (hac : κ ≪ ν.map φ) (hca : ν.map φ ≪ κ) (f : Lp ℂ 2 κ) :
    MemLp (fun y => (root ν κ φ y : ℂ) * f (φ y)) 2 ν := by
  rw [memLp_iff,norm_push hφ hac hca (Lp.aestronglyMeasurable f)]
  exact Lp.eLpNorm_lt_top f

private def pushMap (ν : Measure Y) [IsFiniteMeasure ν] (κ : Measure Z) [IsFiniteMeasure κ]
    (φ : Y → Z) (hφ : Measurable φ) (hac : κ ≪ ν.map φ) (hca : ν.map φ ≪ κ) :
    Lp ℂ 2 κ →ₗᵢ[ℂ] Lp ℂ 2 ν :=
  have hm (f : Lp ℂ 2 κ) := push_memLp hφ hac hca f
  { toFun := fun f => (hm f).toLp _
    map_add' := fun f g => by
      rw [← MemLp.toLp_add]
      refine MemLp.toLp_congr _ _ ?_
      filter_upwards [ae_of_ae_map hφ.aemeasurable (hca.ae_eq (Lp.coeFn_add f g))] with y hy
      change (root ν κ φ y : ℂ) * (f + g) (φ y) = _
      rw [hy]
      exact mul_add _ _ _
    map_smul' := fun c f => by
      rw [RingHom.id_apply,← MemLp.toLp_const_smul]
      refine MemLp.toLp_congr _ _ ?_
      filter_upwards [ae_of_ae_map hφ.aemeasurable (hca.ae_eq (Lp.coeFn_smul c f))] with y hy
      change (root ν κ φ y : ℂ) * (c • f) (φ y) = _
      rw [hy]
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    norm_map' := fun f => by
      change ‖(hm f).toLp _‖ = _
      rw [Lp.norm_toLp,norm_push hφ hac hca (Lp.aestronglyMeasurable f),Lp.norm_def] }

private theorem pushMap_ae (hφ : Measurable φ) (hac : κ ≪ ν.map φ) (hca : ν.map φ ≪ κ) (f : Lp ℂ 2 κ) :
    ⇑(pushMap ν κ φ hφ hac hca f) =ᵐ[ν] fun y => (root ν κ φ y : ℂ) * f (φ y) :=
  (push_memLp hφ hac hca f).coeFn_toLp

/-- An almost everywhere invertible code identifies the L² spaces of
equivalent laws, carrying multipliers to their pullbacks and preserving zeros. -/
theorem exists_push (hφ : Measurable φ) {ψ : Z → Y} (hψ : Measurable ψ)
    (hinv : ∀ᵐ y ∂ν, ψ (φ y) = y) (hac : κ ≪ ν.map φ) (hca : ν.map φ ≪ κ) :
    ∃ U : Lp ℂ 2 κ ≃ₗᵢ[ℂ] Lp ℂ 2 ν,
      (∀ (f : Z → ℂ) (hf : Measurable f) (hb : ∃ K : ℝ, ∀ z, ‖f z‖ ≤ K) (x : Lp ℂ 2 κ),
        U (multiplier κ f hf hb x) = multiplier ν (f ∘ φ) (hf.comp hφ)
          (by obtain ⟨K,hK⟩ := hb; exact ⟨K,fun y => hK (φ y)⟩) (U x)) ∧
      ∀ x : Lp ℂ 2 κ, ∀ᵐ y ∂ν, U x y ≠ 0 ↔ x (φ y) ≠ 0 := by
  have hsurj : Function.Surjective (pushMap ν κ φ hφ hac hca) := by
    intro g
    let g' := (Lp.aestronglyMeasurable g).mk g
    have hg' : StronglyMeasurable g' := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
    let f (z : Z) : ℂ := ((root ν κ φ (ψ z) : ℝ) : ℂ)⁻¹ * g' (ψ z)
    have hf : Measurable f := ((Complex.measurable_ofReal.comp ((measurable_root hφ).comp hψ)).inv).mul
      (hg'.measurable.comp hψ)
    have he : (fun y => (root ν κ φ y : ℂ) * f (φ y)) =ᵐ[ν] g := by
      filter_upwards [hinv,root_pos hφ hca,(Lp.aestronglyMeasurable g).ae_eq_mk] with y h₁ h₂ h₃
      change (root ν κ φ y : ℂ) * (((root ν κ φ (ψ (φ y)) : ℝ) : ℂ)⁻¹ * g' (ψ (φ y))) = g y
      rw [h₁,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h₂.1.ne'),one_mul]
      exact h₃.symm
    have hm : MemLp f 2 κ := by
      rw [memLp_iff,← norm_push hφ hac hca hf.aestronglyMeasurable,eLpNorm_congr_ae he]
      exact Lp.eLpNorm_lt_top g
    refine ⟨hm.toLp f,Lp.ext ?_⟩
    refine (pushMap_ae hφ hac hca _).trans (Filter.EventuallyEq.trans ?_ he)
    filter_upwards [ae_of_ae_map hφ.aemeasurable (hca.ae_eq hm.coeFn_toLp)] with y hy
    rw [hy]
  let U := LinearIsometryEquiv.ofSurjective (pushMap ν κ φ hφ hac hca) hsurj
  have hU (x : Lp ℂ 2 κ) : ⇑(U x) =ᵐ[ν] fun y => (root ν κ φ y : ℂ) * x (φ y) :=
    pushMap_ae hφ hac hca x
  refine ⟨U,?_,?_⟩
  · intro f hf hb x
    apply Lp.ext
    filter_upwards [hU (multiplier κ f hf hb x),hU x,multiplier_ae ν (f ∘ φ) (hf.comp hφ) _ (U x),
      ae_of_ae_map hφ.aemeasurable (hca.ae_eq (multiplier_ae κ f hf hb x))] with y h₁ h₂ h₃ h₄
    rw [h₁,h₃,h₂,h₄]
    change _ = f (φ y) * _
    ring
  · intro x
    filter_upwards [hU x,root_pos hφ hca] with y h₁ h₂
    rw [h₁,mul_ne_zero_iff]
    exact and_iff_right (Complex.ofReal_ne_zero.mpr h₂.1.ne')

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
