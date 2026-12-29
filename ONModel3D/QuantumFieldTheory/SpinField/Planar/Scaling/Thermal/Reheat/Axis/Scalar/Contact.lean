module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Stationary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Joint
import Mathlib.Algebra.QuadraticDiscriminant

/-! Only the dilation flux for two axial magnetic insertions is
needed. Their two small spheres have the same radius. The unknown
contact coefficient cancels when the reference radius is divided out. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Filter MeasureTheory QFTInfra.Foundation Set
open Equator.Rigid (line)
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped Topology

def outside (r ρ : ℝ) : Set (Point 2) :=
  {y | ρ < Interaction.radius y ∧ ρ < Interaction.radius (y - axisPoint r)}

/-- The reflected magnetic pair on the plane through half of the transverse offset. -/
def square (Q : FieldLaw 2) (r : ℝ) (y : Point 2) (j : Fin 3) : ℝ :=
  let d : Point 2 := Pi.single j (y j)
  Equator.Magnetic.kernel Q 4 (fun _ => 0) ![0,axisPoint r,d,axisPoint r+d]

/-- The mixed trace reading and the same scalar contact on every pair. -/
structure Contact (A : FieldLaw 2 → ℝ) (Q : FieldLaw 2) where
  mixed : ℝ → Point 2 → ℝ
  coefficient : ℝ → ℝ
  reflected : ∀ r > (0:ℝ), ∀ y : Point 2, ∀ j : Fin 3, 0 < |y j| → axisPoint r j = 0 →
    ∀ a : ℝ, 0 ≤ square Q r y j + 2*a*mixed r y + a^2 * kernel A Q (axisPoint |y j|)
  integrable : ∀ r > (0:ℝ), ∀ ρ > (0:ℝ), IntegrableOn (mixed r) (outside r ρ)
  flux : ∀ r > (0:ℝ), ∃ b : ℝ, HasDerivAt (fun s => line Q (r * Real.exp s)) b 0 ∧
    Tendsto (fun ρ => (∫ x in outside r ρ, mixed r x) +
      8*Real.pi*coefficient ρ * line Q r) (𝓝[>] 0) (𝓝 b)

variable {S : LatticeFamily} {Q : FieldLaw 2} {A : FieldLaw 2 → ℝ}
    {η c C : ℝ} {r : ℝ}

theorem Contact.schwarz (d : Contact A Q) (hr : 0 < r)
    (y : Point 2) (j : Fin 3) (hy : 0 < |y j|) (hj : axisPoint r j = 0) :
    |d.mixed r y|^2 ≤ square Q r y j * kernel A Q (axisPoint |y j|) := by
  have h (a : ℝ) : 0 ≤ kernel A Q (axisPoint |y j|) * (a*a) +
      (2*d.mixed r y) * a + square Q r y j := by
    linarith only [d.reflected r hr y j hy hj a]
  have hd := discrim_le_zero h
  rw [discrim] at hd
  rw [sq_abs]
  linarith only [hd]

theorem Contact.log_derivative (d : Contact A Q)
    (hz : ∀ t > (0:ℝ), kernel A Q (axisPoint t) = 0)
    (hp : 0 < line Q 1) :
    ∃ b : ℝ, ∀ r > (0:ℝ), HasDerivAt (fun s => line Q (r * Real.exp s)) (b * line Q r) 0 := by
  have hreal (r : ℝ) (hr : 0 < r) := zero_pair (r := r)
    (f := d.mixed r) (fun y j hy hj => ⟨_,d.schwarz hr y j hy hj⟩) hz
  have hflux (r : ℝ) (hr : 0 < r) : ∃ b : ℝ,
      HasDerivAt (fun s => line Q (r * Real.exp s)) b 0 ∧
      Tendsto (fun ρ => 8*Real.pi*d.coefficient ρ * line Q r) (𝓝[>] 0) (𝓝 b) := by
    obtain ⟨b,hd,hl⟩ := d.flux r hr
    refine ⟨b,hd,hl.congr fun ρ => ?_⟩
    rw [integral_eq_zero_of_ae (ae_restrict_of_ae (hreal r hr)),zero_add]
  obtain ⟨b,_,hl⟩ := hflux 1 one_pos
  refine ⟨b / line Q 1,fun r hr => ?_⟩
  obtain ⟨c,hd,hl'⟩ := hflux r hr
  have hh := (hl.div_const (line Q 1)).mul_const (line Q r)
  have he : c = b / line Q 1 * line Q r :=
    tendsto_nhds_unique hl' (hh.congr fun _ => by rw [mul_div_cancel_right₀ _ hp.ne'])
  rw [← he]
  exact hd

theorem Contact.power (d : Contact A Q)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S) (hz : ∀ t > (0:ℝ), kernel A Q (axisPoint t) = 0) :
    1/2 < axisDimension Q ∧ axisDimension Q < 3/4 ∧
    (∀ r > (0:ℝ), profile Q r = r ^ (-2*axisDimension Q)) := by
  have hstrict := (hg.orbit hη hc hC hS hQ).strict
  have hp (r : ℝ) (hr : 0 < r) : 0 < line Q r := by
    have h := hstrict.positive r hr
    rw [component Q hr] at h
    linarith only [h]
  obtain ⟨b,hb⟩ := d.log_derivative hz (hp 1 one_pos)
  have hd (r : ℝ) (hr : 0 < r) (t : ℝ) :
      HasDerivAt (fun s => line Q (r * Real.exp s)) (b * line Q (r * Real.exp t)) t := by
    have h := (hb _ (mul_pos hr (Real.exp_pos t))).comp_of_eq t
      ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
    simpa only [Function.comp_def,mul_one,mul_assoc,← Real.exp_add,add_sub_cancel] using h
  refine stationary hS hg hη hc hC hQ ?_
  intro r hr t
  obtain ⟨_,_,_,hw⟩ := hQ
  have he (s : ℝ) :
      profile (action s Q) r = line Q (r * Real.exp s) / line Q (1 * Real.exp s) := by
    rw [action,flow,hw.profile_zoom hS hg hη hc (Real.exp_pos _)
      (hstrict.positive _ (Real.exp_pos _)) hr,component Q (mul_pos hr (Real.exp_pos _)),
      component Q (Real.exp_pos _),mul_div_mul_left _ _ two_ne_zero,one_mul]
  simp_rw [he]
  convert (hd r hr t).div (hd _ one_pos t) (hp _ (mul_pos one_pos (Real.exp_pos t))).ne' using 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
