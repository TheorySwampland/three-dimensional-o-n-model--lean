module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Embedding.Packet
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A closed one-form with spherical contraction is the gradient of one
spherical scalar. Its spectral measure lies in the light cone, and the
scalar embeds the spectral Hilbert space isometrically. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial

open Set Filter MeasureTheory QFTInfra.Foundation
open Probe (Clock)
open Critical.Rotation (EnergyPoint rightPlane)
open NonGaussian.Harmonic
open NonGaussian.Harmonic.Pair (axisPoint)
open NonGaussian.Harmonic.Spectrum (Law place place_sq)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (SpaceTimeHankelPositive)
open UniqueCFT.GNS.Spectrum.Wick (SameGram)
open scoped InnerProductSpace ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {V : Plane → E →L[ℂ] E} {w : Fin 3 → ℝ × Plane → E}

/-- The two-point function of the primitive. -/
def kernel (w : Fin 3 → ℝ × Plane → E) (X : Point 2) : ℝ :=
  (⟪primitive w (Magnetic.length X/2,0),primitive w (Magnetic.length X/2,0)⟫_ℂ).re

private theorem axis_length {r : ℝ} (hr : 0 ≤ r) : Magnetic.length (axisPoint r) = r := by
  have h := Magnetic.length_sq (axisPoint r)
  have h' : Magnetic.length (axisPoint r)^2 = r^2 := by
    rw [h]
    simp [axisPoint,Fin.sum_univ_succ]
  exact (sq_eq_sq₀ (norm_nonneg _) hr).mp h'

omit [CompleteSpace E] in
theorem kernel_radial : NonGaussian.Harmonic.Spectrum.Radial (kernel w) := by
  intro X
  rw [kernel,kernel,axis_length (r := Magnetic.length X) (norm_nonneg _)]

variable (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V) (hs : Spherical w)
include hw h hV

theorem kernel_axis {r : ℝ} (hr : 0 < r) : profile C (primitive w) r = (kernel w (axisPoint r) : ℂ) := by
  rw [profile_real (hw.primitive_orbit h hV) h hV hr,kernel,axis_length hr.le]
  exact (inner_self_ofReal_re _).symm

include hs

theorem pair_kernel {p q : ℝ × Plane} (hp : p ∈ upper) (hq : q ∈ upper) :
    ⟪primitive w p,primitive w q⟫_ℂ = (kernel w (place (p.1+q.1) (q.2-p.2)) : ℂ) := by
  have hp' : 0 < p.1 := hp
  have hq' : 0 < q.1 := hq
  let a := p.1+q.1
  let l := Magnetic.length (place a (q.2-p.2))
  have ha : 0 < a := add_pos hp' hq'
  have hl : l^2 = a^2+‖q.2-p.2‖^2 := place_sq _ _
  have hl' : 0 < l := (norm_nonneg _).lt_of_ne' fun hh => by
    have : l = 0 := hh
    rw [this] at hl
    have : 0 < a^2+‖q.2-p.2‖^2 := by positivity
    exact this.ne (by simpa using hl)
  have hO := hw.primitive_orbit h hV
  rw [hO.pair hO h hV (p' := (a/2,0)) (q' := (a/2,q.2-p.2)) hp hq (half_pos ha) (half_pos ha)
    (add_halves a).symm (sub_zero _).symm,hw.spherical h hV hs ha hl' (z := 0) (by simp [hl])]
  exact (inner_self_ofReal_re _).symm

private theorem positive {d : ℝ} (hd : 0 < d) :
    SpaceTimeHankelPositive (fun t (y : Plane) => (kernel w (place (d+t) y) : ℂ)) := by
  intro ι _ s hs' x c t ht
  let v (i : ι) := primitive w ((d+t)/2+s i,-x i)
  have hu (i : ι) : ((d+t)/2+s i,-x i) ∈ upper := by
    have := hs' i
    change 0 < (d+t)/2+s i
    positivity
  have he : (∑ i, ∑ j, star (c i) * c j * (kernel w (place (d+(t+s i+s j)) (x i-x j)) : ℂ)) =
      ⟪∑ i, c i • v i,∑ i, c i • v i⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left,inner_smul_right,pair_kernel hw h hV hs (hu i) (hu j),mul_assoc]
    rw [show ((d+t)/2+s i,-x i).1+((d+t)/2+s j,-x j).1 = d+(t+s i+s j) by dsimp only; ring,
      show ((d+t)/2+s j,-x j).2-((d+t)/2+s i,-x i).2 = x i-x j by dsimp only; abel]
    rfl
  rw [he,inner_self_eq_norm_sq_to_K]
  exact pow_nonneg (Complex.zero_le_real.mpr (norm_nonneg (∑ i, c i • v i))) 2

/-- The scalar potential of the one-form, with its spectrum and embedding. -/
theorem exists_spectrum : ∃ (σ : Measure EnergyPoint) (hσ : Law (kernel w) σ) (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E),
    ∀ z : Embedding.Site, J (Embedding.packet hσ z) = primitive w (z.1.val,z.2) := by
  have hO := hw.primitive_orbit h hV
  obtain ⟨σ,hσ⟩ := law_of_radial kernel_radial (profile_diff hO h hV) (fun δ hδ => profile_bound hO h hV hδ)
    (fun r hr => kernel_axis hw h hV hr) fun d hd => positive hw h hV hs hd
  have hg : SameGram (Embedding.packet hσ) (fun z : Embedding.Site => primitive w (z.1.val,z.2)) := fun z q => by
    rw [Embedding.packet_inner,pair_kernel hw h hV hs (p := (z.1.val,z.2)) (q := (q.1.val,q.2)) z.1.property
      q.1.property,add_comm]
  exact ⟨σ,hσ,hg.isometry (Embedding.packet_total hσ),hg.isometry_apply (Embedding.packet_total hσ)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial
end
