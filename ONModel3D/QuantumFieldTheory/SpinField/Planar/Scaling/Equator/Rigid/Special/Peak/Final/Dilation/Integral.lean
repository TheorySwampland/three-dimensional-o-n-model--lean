module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Dilation.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Carry.Segment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrate first along the relative time interval,
then over the compact phase cube. Only an absolute bound on
the scalar derivative error is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Dilation

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Equator.Quiet.Profile.Insertion (kernel kernel_smooth)
open Equator.Quiet.Profile (gain)
open Equator.Quiet.Profile.Transport.Ward (dilation dilation_value dilation_weight
  scalar variation variation_eq)
variable {L G : Point 2 → ℝ} {c y : Point 2} {h r : ℝ}

open Construction.Response.Cell (cube compact_cube cube_mass)
open Phase (offset)

variable (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hw : 0 < w.f) (hs : 0 ≤ s)

include hν hρ hw hs in
theorem integrable (h t : ℝ) :
    IntegrableOn (fun y => Pole.reading F w h t s (offset F y)) cube := by
  let _ : CompactSpace cube := isCompact_iff_compactSpace.mp compact_cube
  have hc : Continuous (fun y : cube => offset F y) := continuous_subtypeVal.const_smul (exp (-F.t))
  have ht := (continuous_const (y := t) : Continuous (fun _ : cube => t))
  have hf := Phase.supported hν hw ht hc hs
  have hd := Continuity.variation hν hf (Phase.length_joint ht hc hs) (Phase.sensor_joint ht hc h)
  exact (continuousOn_iff_continuous_domRestrict.mpr
    (Continuity.tilted hρ hf (hd.field hρ)).neg).integrableOn_compact compact_cube

include hν hρ hA hw hs

theorem interchange (h : ℝ) (hL : 0 < w.L) :
    let g (t : ℝ) (y : Point 2) := Phase.rate F w h t s (offset F y)
    IntegrableOn (fun y => ∫ t in (0:ℝ)..1, g t y) cube ∧
    (∫ t in (0:ℝ)..1, Phase.averaged F w h t s) =
      ∫ y in cube, ∫ t in (0:ℝ)..1, g t y := by
  intro g
  let S := Icc (0:ℝ) 1
  have hS : IsCompact S := isCompact_Icc
  let _ : CompactSpace (S ×ˢ cube : Set (ℝ × Point 2)) :=
    isCompact_iff_compactSpace.mp (hS.prod compact_cube)
  have hc : ContinuousOn (Function.uncurry g) (S ×ˢ cube) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have ht : Continuous (fun a : (S ×ˢ cube : Set (ℝ × Point 2)) => a.val.1) :=
      continuous_subtypeVal.fst
    have hx : Continuous (fun a : (S ×ˢ cube : Set (ℝ × Point 2)) => a.val.2) :=
      continuous_subtypeVal.snd
    exact Phase.rate_joint hν hρ hA hw h ht (hx.const_smul (exp (-F.t))) hs
  have hi : Integrable (Function.uncurry g) ((volume.restrict S).prod (volume.restrict cube)) := by
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact (hS.prod compact_cube)
  simp only [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  refine ⟨hi.swap.integral_prod_left,?_⟩
  simp_rw [fun t => (Phase.averaged_eq hν hρ hA hw h t hs hL).2]
  exact integral_integral_swap hi

theorem averaged {J : ℝ} (hL : 0 < w.L)
    (hh : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ cube,
      |rate F w h t s (offset F y) - Phase.rate F w h t s (offset F y)| ≤ J) :
    |Pole.H F w h 0 s - Pole.H F w h 1 s - ∫ t in (0:ℝ)..1, Phase.averaged F w h t s| ≤ J := by
  obtain ⟨hi,he⟩ := interchange hν hρ hA hw hs h hL
  have h₀ := integrable hν hρ hw hs h 0
  have h₁ := integrable hν hρ hw hs h 1
  change |(∫ y in cube, Pole.reading F w h 0 s (offset F y)) -
    (∫ y in cube, Pole.reading F w h 1 s (offset F y)) - _| ≤ _
  rw [he,← integral_sub h₀ h₁,← integral_sub (Integrable.sub' h₀ h₁) hi]
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const_ae (C := J) compact_cube.measure_lt_top ?_).trans ?_
  · filter_upwards [ae_restrict_mem compact_cube.measurableSet] with y hy
    have hc : ContinuousOn (fun t => Phase.rate F w h t s (offset F y)) (Icc (0:ℝ) 1) :=
      continuousOn_iff_continuous_domRestrict.mpr (Phase.rate_joint hν hρ hA hw h
        continuous_subtypeVal continuous_const hs)
    have hd := Carry.integrate_error (f := fun t => -Pole.reading F w h t s (offset F y))
      (K := J) hc (fun t ht => ⟨_,((reading hν hρ hw hs h t (offset F y)).neg).congr_deriv
        (show - -rate F w h t s (offset F y) = Phase.rate F w h t s (offset F y) +
          (rate F w h t s (offset F y) - Phase.rate F w h t s (offset F y)) by ring),hh t ht y hy⟩)
    rw [neg_sub_neg] at hd
    exact (Real.norm_eq_abs _).le.trans hd
  · rw [cube_mass,mul_one]

end Dilation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
