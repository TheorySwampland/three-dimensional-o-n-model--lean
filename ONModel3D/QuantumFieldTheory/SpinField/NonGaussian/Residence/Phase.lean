module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Tilt

/-! The zero, first and second moments of a second-harmonic window
under a first-coordinate insertion. The two finite endpoints are
retained throughout the rotation calculation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram Bridge
open Critical (rotate)
open Charge (realHarmonic continuous_realHarmonic)

variable {β : ℝ} [IsBoundaryPhase β]

local notation "μ" => XY.freeState β
local notation "G" => spinTwoPoint μ

theorem re_point (s : Spin 2) : XY.re (XY.point s) = s.val 0 := by
  have h := Complex.orthonormalBasisOneI_repr_apply (XY.complexCoord s.val)
  exact (congrFun ((congrArg (fun v : SpinSpace 2 => v.ofLp)
    (XY.complexCoord.symm_apply_apply s.val).symm).trans h) 0).symm

theorem realHarmonic_square (x : Site) (σ : SpinConfiguration 2) :
    realHarmonic x σ = 2 * (σ x).val 0 ^ 2 - 1 := by
  let z := XY.point (σ x)
  have h := XY.real_div z z
  rw [div_self'] at h
  rw [realHarmonic,sq,XY.real_mul,← re_point]
  change XY.re z * XY.re z - XY.im z * XY.im z = 2 * XY.re z ^ 2 - 1
  rw [show XY.re 1 = 1 by simp [XY.re]] at h
  linarith only [h]

def dipole (a b : Site) (σ : SpinConfiguration 2) : ℝ :=
  XY.re (XY.point (σ a) / XY.point (σ b))

theorem continuous_dipole (a b : Site) : Continuous (dipole a b) :=
  XY.continuous_re.comp ((XY.point.continuous.comp (continuous_apply a)).div'
    (XY.point.continuous.comp (continuous_apply b)))

theorem dipole_rotate (z : Circle) (a b : Site) (σ : SpinConfiguration 2) :
    dipole a b (rotate (XY.spinMul z) σ) = dipole a b σ := by
  rw [dipole,point_rotate,point_rotate,mul_div_mul_left_eq_div,dipole]

theorem source_split (a b : Site) (σ : SpinConfiguration 2) :
    2 * source a b σ = dipole a b σ + harmonic a b σ := by
  rw [source,dipole,harmonic,XY.real_div,XY.real_mul,re_point,re_point]
  ring

theorem source_flip {z : Circle} (hz : z*z = -1) (a b : Site) (σ : SpinConfiguration 2) :
    source a b (rotate (XY.spinMul z) σ) = dipole a b σ - source a b σ := by
  have h := source_split a b (rotate (XY.spinMul z) σ)
  rw [dipole_rotate,harmonic_flip hz] at h
  linarith only [h, source_split a b σ]

private theorem average {F H : SpinConfiguration 2 → ℝ} (hf : Continuous F) (z : Circle)
    (he : ∀ σ, F σ + F (rotate (XY.spinMul z) σ) = H σ) :
    2 * (∫ σ, F σ ∂(μ).toMeasure) = ∫ σ, H σ ∂(μ).toMeasure := by
  have hr := (Threshold.reflected (Threshold.free_boundary (β := β))).2.1
  have hc : Continuous (rotate (XY.spinMul z)) := (rotateConfig _).continuous
  have hf' : Continuous (fun σ => F (rotate (XY.spinMul z) σ)) := hf.comp hc
  simp_rw [← he]
  rw [integral_add (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hf'.integrable_of_hasCompactSupport (.of_compactSpace _)),
    hr.integral_rotate _ hf, two_mul]

theorem integral_source (b : Site) : (∫ σ, source 0 b σ ∂(μ).toMeasure) = G b / 2 := by
  obtain ⟨hr,hs,_⟩ := Threshold.reflected (Threshold.free_boundary (β := β))
  have h := hs.coordinate_pair hr.stationary 0 0 b
  norm_num only [sub_zero,PNat.val_ofNat,Nat.cast_ofNat] at h
  exact h

theorem integral_source_first (b x : Site) :
    (∫ σ, source 0 b σ * realHarmonic x σ ∂(μ).toMeasure) =
      Arm.visitMoment μ x b / 4 := by
  obtain ⟨z,hz⟩ := XY.exists_square_root (-1)
  have h := average (β := β) (F := fun σ => source 0 b σ * harmonic x x σ)
    (H := fun σ => harmonic x x σ * harmonic 0 b σ)
    ((continuous_source 0 b).mul (continuous_harmonic x x)) z (by
      intro σ
      rw [source_flip hz,harmonic_flip hz]
      linear_combination (harmonic x x σ) * source_split 0 b σ)
  rw [integral_harmonic_mul Threshold.free_boundary,harmonic_diag] at h
  have he : fourPoint μ x x 0 b = Arm.visitMoment μ x b := by
    simp only [fourPoint,Arm.visitMoment,sq]
  linarith only [h,he]

/-- The oriented six-point character in the doubled pair comparison. -/
def sixReading (b x y : Site) (σ : SpinConfiguration 2) : ℝ :=
  XY.re (XY.point (σ x)^2 / XY.point (σ y)^2 * (XY.point (σ 0) / XY.point (σ b)))

variable (β) in
def six (b x y : Site) : ℝ := ∫ σ, sixReading b x y σ ∂(μ).toMeasure

theorem continuous_sixReading (b x y : Site) : Continuous (sixReading b x y) := by
  apply XY.continuous_re.comp
  fun_prop

theorem integral_source_second (b x y : Site) :
    (∫ σ, source 0 b σ * (realHarmonic x σ * realHarmonic y σ) ∂(μ).toMeasure) =
      (six β b x y + six β b y x) / 8 := by
  obtain ⟨z,hz⟩ := XY.exists_square_root (-1)
  let d := dipole 0 b
  let p := fun σ => harmonic x x σ * harmonic y y σ
  have hc : Continuous p := (continuous_harmonic x x).mul (continuous_harmonic y y)
  have h₁ := average (β := β) (F := fun σ => source 0 b σ * p σ) (H := fun σ => d σ * p σ)
    ((continuous_source 0 b).mul hc) z (by
      intro σ
      simp only [p,d,source_flip hz,harmonic_flip hz,neg_mul_neg]
      ring)
  let t : Circle := ⟨Complex.I,by change Complex.I ∈ Metric.sphere (0 : ℂ) 1; simp⟩
  obtain ⟨u,hu⟩ := XY.exists_square_root t
  have hrot (w : Site) (σ : SpinConfiguration 2) :
      harmonic w w (rotate (XY.spinMul u) σ) = -XY.im (XY.point (σ w) ^ 2) := by
    rw [harmonic_rotate,hu,XY.real_mul]
    simp [t,XY.re,XY.im,sq]
  have h₂ := average (β := β) (F := fun σ => d σ * p σ)
    (H := fun σ => (sixReading b x y σ + sixReading b y x σ) / 2)
    ((continuous_dipole 0 b).mul hc) u (by
      intro σ
      simp only [d,p,dipole_rotate,hrot]
      simp only [harmonic_diag,realHarmonic,sixReading,dipole]
      rw [mul_comm (XY.point (σ x)^2 / XY.point (σ y)^2),
        mul_comm (XY.point (σ y)^2 / XY.point (σ x)^2), ← inv_div
          (XY.point (σ x)^2) (XY.point (σ y)^2), ← div_eq_mul_inv]
      rw [XY.real_mul, XY.real_div _ (XY.point (σ x)^2 / XY.point (σ y)^2),
        XY.real_div (XY.point (σ x)^2) (XY.point (σ y)^2)]
      ring)
  rw [integral_div,integral_add
    ((continuous_sixReading b x y).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_sixReading b y x).integrable_of_hasCompactSupport (.of_compactSpace _))] at h₂
  simp only [p,harmonic_diag] at h₁ h₂
  unfold six
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence
end
