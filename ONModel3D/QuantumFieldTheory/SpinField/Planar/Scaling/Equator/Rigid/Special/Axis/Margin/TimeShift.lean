module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.TimePhase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Window
import Mathlib.Tactic.Ring

/-! Moving the past tip translates the real test and preserves the vector spectrum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open MeasureTheory Filter Set Critical QFTInfra.Foundation
open Critical.Rotation (EnergyPoint Plane)
open NonGaussian.Harmonic.Spectrum (Law)
open Poisson (transform)
open UniqueCFT.Geometry.Wedge (ofSpaceTime)

variable {σ : Measure EnergyPoint}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem transform_translate (a : ℝ) (f : ℝ → ℝ) (z : EnergyPoint) :
    transform (fun s => f (s - a)) z.1 = timePhaseSymbol a z * transform f z.1 := by
  have hs : Packet.shifted 0 a 0 f = fun s => f (s - a) := by
    funext s
    simp [Packet.shifted]
  simpa [hs, timePhaseSymbol] using Packet.shifted_transform 0 a 0 f z.1

open Classical in
private theorem apply_shift (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E) (a : ℝ) {F G : EnergyPoint → ℂ}
    (h : ∀ z, G z = timePhaseSymbol a z * F z) :
    (if hF : MemLp F 2 σ then shiftedEmbedding J a (hF.toLp F) else 0) =
      (if hG : MemLp G 2 σ then J (hG.toLp G) else 0) := by
  have hmem : MemLp G 2 σ ↔ MemLp F 2 σ := by
    rw [funext h]
    exact timePhase_memLp_iff a
  by_cases hF : MemLp F 2 σ
  · have hG := hmem.mpr hF
    rw [dite_eq_left hF, dite_eq_left hG]
    change J (timePhase a (hF.toLp F)) = J (hG.toLp G)
    apply congrArg J
    apply Lp.ext
    filter_upwards [timePhase_apply a (hF.toLp F), hF.coeFn_toLp, hG.coeFn_toLp] with z h1 h2 h3
    rw [h1, h2, h3, h]
  · rw [dite_eq_right hF, dite_eq_right (mt hmem.mp hF)]

theorem vector_shift (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E) (a : ℝ) (f : ℝ → ℝ) :
    vector (shiftedEmbedding J a) f = vector J (fun s => f (s - a)) :=
  apply_shift J a (transform_translate a f)

theorem smearedVector_shift (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E) (a : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    smearedVector (shiftedEmbedding J a) f n = smearedVector J (fun s => f (s - a)) n := by
  apply apply_shift J a
  intro z
  rw [smearedTransform, smearedTransform, transform_translate, mul_assoc]

theorem location_shift (a : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    location 0 '' tsupport (spacetimeWindow (fun s => f (s - a)) n) =
      location a '' tsupport (spacetimeWindow f n) := by
  let e : ℝ × Plane ≃ₜ ℝ × Plane := Homeomorph.addRight (-a, 0)
  have he : spacetimeWindow (fun s => f (s - a)) n = spacetimeWindow f n ∘ e := by
    funext p
    change f (p.1 - a) * spatialWindow n p.2 = f (p.1 + -a) * spatialWindow n (p.2 + 0)
    rw [sub_eq_add_neg, add_zero]
  have hl (p : ℝ × Plane) : location a (e p) = location 0 p := by
    change ofSpaceTime (a + (p.1 + -a)) ((p.2 + 0) 0) ((p.2 + 0) 1) =
      ofSpaceTime (0 + p.1) (p.2 0) (p.2 1)
    simp only [add_zero, zero_add]
    congr 1
    ring
  rw [he, tsupport_comp_eq_preimage]
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨e p, hp, hl p⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨e.symm p, ?_, (hl (e.symm p)).symm.trans (by rw [e.apply_symm_apply])⟩
    simpa only [mem_preimage, e.apply_symm_apply] using hp

theorem shiftedEmbedding_represents {G : Point 2 → ℝ} {M : MomentFamily 2} {K : Rotation.Kernel 2}
    {c : ℝ} {hr : Rotation.JointMirrors M} (hσ : Law G σ) (hd : Rotation.ChartDensity M K)
    (J : Lp ℂ 2 σ →ₗᵢ[ℂ] (hr.axis 0).gram.Space)
    (hJ : ∀ z, J (Embedding.packet hσ z) = Embedding.spin (hr.axis 0) c z)
    (a : ℝ) {X : Lp ℂ 2 σ} {ρ : FiniteMeasure EnergyPoint}
    (hρ : Packet.Represents (hr.axis 0) (J X) ρ) :
    Packet.Represents (hr.axis 0) (shiftedEmbedding J a X) ρ := by
  rw [vectorSpectrum_unique hσ hd J hJ (hr := hr) hρ, ← vectorSpectrum_timePhase a X]
  exact vectorSpectrum_represents hσ hd J hJ (hr := hr) (timePhase a X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
