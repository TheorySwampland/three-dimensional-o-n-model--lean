module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time

/-! A bounded classical slab glues to a future reading at its upper time layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (lower upper)
open Scaling.Equator.Loop.Time.Light.Plane (Whole forward timeTranslate timeTranslate_ae)
open scoped ComplexInnerProductSpace

local notation "Config" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

structure SlabRead (w : ℕ) where
  value : Config → ℝ
  lower_read : Measurable[observed 2 (lower 0 w)] value
  upper_read : Measurable[observed 2 (upper 0 0)] value
  bound : ∀ σ, |value σ| ≤ 1

theorem SlabRead.measurable {w : ℕ} (D : SlabRead w) : Measurable D.value :=
  D.upper_read.mono (observed_le 2 _) le_rfl

def SlabRead.complex {w : ℕ} (D : SlabRead w) : Config → ℂ := fun σ => D.value σ

theorem SlabRead.bounded {w : ℕ} (D : SlabRead w) : Bounded D.complex :=
  ⟨1,fun σ => by simpa only [SlabRead.complex,Complex.norm_real,Real.norm_eq_abs] using D.bound σ⟩

theorem SlabRead.future {w : ℕ} (D : SlabRead w) :
    Measurable[observed 2 (upper 0 0)] D.complex := Complex.continuous_ofReal.measurable.comp D.upper_read

theorem future_after_nonneg {V : Config → ℂ} {m : ℕ}
    (hV : Measurable[observed 2 (upper 0 0)] V) : Measurable[observed 2 (upper 0 0)] (translate m V) := by
  apply (translate_upper hV m).mono _ le_rfl
  apply observed_mono
  intro x hx
  change (m:ℤ)+0 ≤ x 0 at hx
  change 0 ≤ x 0
  omega

theorem SlabRead.apply_project {w : ℕ} (D : SlabRead w) (V : Config → ℂ)
    (hV : Measurable[observed 2 (upper 0 0)] V) (hb : Bounded V) :
    project (readLp ν (fun σ => D.complex σ * translate w V σ) (D.future.mul (future_after_nonneg hV))
      (D.bounded.mul (hb.comp _))) = slab hν w D.value D.measurable D.bound (project (readLp ν V hV hb)) := by
  apply project_ext ν
  intro U hU bU
  let u := readLp ν U hU bU
  let v := readLp ν V hV hb
  let M := Sheet.mul ν.toMeasure D.value D.measurable D.bound
  let X := fun σ => D.complex σ * U σ
  have hu : ⇑(M u) =ᵐ[ν.toMeasure] X := by
    filter_upwards [mul_ae ν.toMeasure D.value D.measurable D.bound u,readLp_ae ν U hU bU]
      with σ hσ huσ
    change (M u) σ = D.complex σ * u σ at hσ
    rwa [huσ] at hσ
  have hmX : Measurable[observed 2 (lower 0 w)] X := by
    refine (Complex.continuous_ofReal.measurable.comp D.lower_read).mul (hU.mono (observed_mono ?_) le_rfl)
    intro x hx
    change x 0 ≤ (w:ℤ)
    rw [show x 0 = 0 from hx]
    exact Int.natCast_nonneg w
  have haX : Measurable[observed 2 (lower 0 0)] (translate (-(w:ℤ)) X) := by
    have h := translate_lower hmX (-(w:ℤ))
    rw [show -(w:ℤ)+(w:ℤ) = 0 by omega] at h
    exact h
  have hp := Scaling.Thermal.Bond.shift_preserves hν (Pi.single 0 (-(w:ℤ)))
  have hXM : timeTranslate hν (-(w:ℤ)) (M u) ∈ lpMeas ℂ ℂ (observed 2 (lower 0 0)) 2 ν.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,haX.stronglyMeasurable,
      (timeTranslate_ae hν _ _).trans (hp.quasiMeasurePreserving.ae_eq_comp hu)⟩
  have hv : v ∈ lpMeas ℂ ℂ (observed 2 (upper 0 0)) 2 ν.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,hV.stronglyMeasurable,readLp_ae ν V hV hb⟩
  rw [project_inner,slab_inner,project_test ν U hU bU,readLp_inner]
  change _ = ⟪u,M (timeTranslate hν w (project v).val)⟫
  rw [← ContinuousLinearMap.adjoint_inner_left,show M.adjoint = M from mul_adjoint _ _ _ _]
  calc
    _ = ⟪M u,timeTranslate hν w v⟫ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      have hp' := Scaling.Thermal.Bond.shift_preserves hν (Pi.single 0 (w:ℤ))
      filter_upwards [hu,(timeTranslate_ae hν w v).trans (hp'.quasiMeasurePreserving.ae_eq_comp
        (readLp_ae ν V hV hb))] with σ h₁ h₂
      rw [h₁,h₂,RCLike.inner_apply',starRingEnd_apply]
      simp only [X,translate,Function.comp_apply,star_mul,SlabRead.complex,Complex.star_def,
        Complex.conj_ofReal,mul_assoc]
    _ = _ := by
      rw [translate_inner,translate_inner]
      exact cross_inner hν hXM hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time
end
