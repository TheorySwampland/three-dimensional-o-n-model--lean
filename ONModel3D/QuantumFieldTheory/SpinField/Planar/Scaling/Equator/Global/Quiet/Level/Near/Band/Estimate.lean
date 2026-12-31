module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Band.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Response.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Tilt.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Tilt.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Spherical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-! A common ray estimate supplies all the masked angular grids,
with the full constant correction left in place. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Band

open Critical Filter MeasureTheory Real Set NonGaussian
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future space)
open Planar.Recovery.Strong.Magnetic (info)
open Level.Near.Tilt (translate_ae)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q P : FieldLaw 2} {m : MomentFamily 2} {hm : RepresentsMoments Q m}
    {c Δ A s σ δ D B : ℝ} {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {F G : Point 2 → ℝ} {X Y y : Lp ℝ 2 Q.toMeasure}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {J : space Q →ₗᵢ[ℂ] H}

theorem Estimate.control (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (h : Estimate P hm c Δ A s σ δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hA : 0 < A) (hact : Fan.Acts M J hm c)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hf : Upper (3-Δ) A F) (hg : Upper (3-Δ) A G)
    (hF : Confined s F) (hG : Confined s G)
    (hx : DensityReads hu (future.indicator F) X)
    (hy : DensityReads hu (future.indicator G) Y)
    (hB : 0 < B) (ht : Tame Q.toMeasure rate B y)
    (hσ : 0 < σ) (hd : π*(2*(2*σ)) ≤ D) :
    let u := Tilt.translate (X-Y) (correction P (X-Y))
    MemLp (fun w => exp (y w)*exp (u w)) 2 Q.toMeasure ∧
    AEStronglyMeasurable[info future] (⇑u) Q.toMeasure ∧
    Tame P.toMeasure rate D u ∧ (∫ w, u w ∂P.toMeasure) = 0 ∧
    Tilt.Sectors M J P (tilt_preserving hν hS hp hQ) y u D := by
  intro u
  have hd' : Δ ∈ Ioo (0:ℝ) (3/2) := ⟨hΔ.1,by linarith only [hΔ.2]⟩
  have h₀ : 0 < A * prepareScale Δ := mul_pos hA (prepareScale_pos _)
  have h₁ := (h.full hν hS hp hQ hΔ hA hf hF hx).1
  have h₂ := (h.full hν hS hp hQ hΔ hA hg hG hy).1
  have h₃ : Tame P.toMeasure rate (π*(2*σ)) (X-Y : Lp ℝ 2 Q.toMeasure) := by
    rw [mul_left_comm]
    exact tame_sub h.ac h₁ h₂
  have h₄ := Tilt.translate_tame h.ac h₃ (Tilt.mean_tame (by positivity) h₃)
  refine ⟨translated_mem ht hB (tame_sub (Measure.AbsolutelyContinuous.refl Q.toMeasure)
      (hx.control hΔ hr hf hA) (hy.control hΔ hr hg hA)) (by positivity) _,
    translated_future (hx.measurable_future hd' hf) (hy.measurable_future hd' hg) _,
    h₄.mono rate_pos (by positivity) (by linarith only [hd]),correct h.ac (by positivity) h₃,
    fun a ha ha' _ => ?_⟩
  obtain ⟨U,hu'⟩ := (hf.masked a).reads hu hd'
  obtain ⟨V,hv'⟩ := (hg.masked a).reads hu hd'
  have hg' := h.grid hν hS hp hQ hΔ hA hact hf hg hF hG ha ha' hu' hv'
  obtain ⟨h₅,h₆⟩ := centered_grid hg' h.ac (by positivity) h₃ hd
  have h₇ := h.sector hν hS hp hQ hΔ hA hf hF hx ha ha' hu'
  have h₈ := h.sector hν hS hp hQ hΔ hA hg hG hy ha ha' hv'
  refine ⟨Tilt.translate (U-V) (correction P (X-Y)),translated_mem ht hB
    (tame_sub (Measure.AbsolutelyContinuous.refl Q.toMeasure) (hu'.control hΔ hr (hf.masked a) hA)
      (hv'.control hΔ hr (hg.masked a) hA)) (by positivity) _,
    translated_future (hu'.measurable_future hd' (hf.masked a)) (hv'.measurable_future hd' (hg.masked a)) _,
    h₅,(centered_remainder h.ac _ h₇ h₈).mono rate_pos (by positivity) ?_,h₆⟩
  have hh := mul_le_mul_of_nonneg_right hd ha.le
  linarith only [hh,mul_pos (mul_pos pi_pos ha) hσ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Band

/-! Numerical criteria for a perturbation of the uniform
spherical source. A first moment bound pays for the angular
grids. Only the vacuum norm enters the exponential deviation. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Band

open Critical Critical.Interaction Filter MeasureTheory Set Real NonGaussian
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Level.Near.Strip (normOrder massOrder normCost massCost)
open Sphere (whole)
open Response (scaleFactor)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q P : FieldLaw 2} {m : MomentFamily 2} {hm : RepresentsMoments Q m}
    {Δ T A s σ δ t K l : ℝ} {F G : Point 2 → ℝ} {X Y : Lp ℝ 2 Q.toMeasure}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hc : Stress.ConformalLaw (Rigid.normalizedLaw Q) Δ)

local notation "u₀" => And.left (And.right (Sphere.calibrate hν hS hp hQ hd))
local notation "c₀" => (√(Rigid.line Q 1))⁻¹

include hz hc

theorem estimate (hm : RepresentsMoments Q m)
    (hP : P.toMeasure = Q.toMeasure.tilted (fun w => T * whole u₀ w))
    (hT : 0 ≤ T) (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4))
    (hA : 0 ≤ A) (hs : 0 < s) (hσ : 0 < σ)
    (h₁ : A*s^massOrder*massCost*pressure u₀ T ≤ σ)
    (h₂ : A*s^(normOrder Δ)*normCost Δ ≤ σ) :
    Estimate P hm c₀ Δ A s (σ*scaleFactor) (A*s^(normOrder Δ)*normCost Δ) where
  ac := by rw [hP]; exact tilted_absolutelyContinuous _ _
  rot := preserved u₀ hz hP (Sphere.calibrate hν hS hp hQ hd).1 (tilt_preserving hν hS hp hQ)
  ray h h' := ⟨tame_ray hz hν hS hp hQ hd hc hP hT hΔ h h' hA hs hσ h₁ h₂,
    norm_ray u₀ h h' hΔ hA hs⟩

theorem perturbation (hP : P.toMeasure = Q.toMeasure.tilted (fun w => T * whole u₀ w))
    (hT : 0 ≤ T) (hA : 0 < A)
    (h : Estimate P hm c₀ Δ A s σ δ)
    (hf : Upper (3-Δ) A F) (hg : Upper (3-Δ) A G)
    (hF : Confined s F) (hG : Confined s G)
    (hx : DensityReads u₀ (future.indicator F) X)
    (hy : DensityReads u₀ (future.indicator G) Y)
    (hl : 0 ≤ l) (hfit : l*A ≤ T) (hk : l^2 * (2*(δ*π)^2) < K) :
    let u := Tilt.translate (X-Y) (correction P (X-Y))
    Integrable (fun w => exp (l*u w)) P.toMeasure ∧
      (∫ w, exp (l*u w) ∂P.toMeasure) ≤ exp K := by
  intro u
  have hΔ := prepare_dimension hν hS hp hQ hd
  have h₁ := (h.full hν hS hp hQ hΔ hA hf hF hx).2
  have h₂ := (h.full hν hS hp hQ hΔ hA hg hG hy).2
  have hh : l^2 * (‖X‖^2 + ‖Y‖^2) < K := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hk
    rw [two_mul]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ _) (pow_le_pow_left₀ (norm_nonneg _) h₂ _)
  have hv := Response.change_upper hz hν hS hp hQ hd hc hT hl hfit hf hg hx hy hh
  change Response.Change (Q.toMeasure.tilted (fun w => T * whole u₀ w)) K
    (fun w => l * (X-Y : Lp ℝ 2 Q.toMeasure) w) at hv
  rw [← hP] at hv
  have he : (fun w => exp (l * u w)) =ᵐ[P.toMeasure]
      fun w => exp (l * ((X-Y : Lp ℝ 2 Q.toMeasure) w - ∫ v, (X-Y : Lp ℝ 2 Q.toMeasure) v ∂P.toMeasure)) := by
    filter_upwards [h.ac.ae_le (Tilt.translate_ae (X-Y) (correction P (X-Y)))] with w hw
    unfold u
    rw [hw,correction]
    rfl
  exact ⟨hv.exponential.1.congr he.symm,(integral_congr_ae he).trans_le hv.exponential.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Band
end
