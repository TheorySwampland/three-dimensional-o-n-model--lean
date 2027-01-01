module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Spot.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Optics.Growth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Average on the original phase cube, with a price polynomial in the band width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut_mem cut_one)
open Source.Motion (D D_pos)
open Source.Lattice (chartDecay chartDecay_pos Window)
open QFTInfra.Foundation (Point radius)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {w : Window}
    {s t E B C R d h : ℝ} {x y c : Point 2}

variable {i k : Site}


open Construction.Response.Cell (cube cube_mass compact_cube displacement)
open Optics (Moderate)

theorem total_price {U : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C) (hU : 0 ≤ U) :
    Moderate (total B C U) := by
  have hp := zero_le_one.trans hB
  unfold total motion price loss mass Optics.cost
  repeat' first
    | exact Moderate.variable_price
    | apply Moderate.add
    | apply Moderate.mul
    | apply Moderate.pow
    | apply Moderate.constant; positivity

theorem Setup.center_small (p : Setup F w t R d) {z : Point 2} (hz : z ∈ cube) :
    ‖exp (-F.t) • z‖ ≤ 1 := by
  have h := displacement hz (exp (-F.t))
  rw [abs_of_pos (exp_pos _)] at h
  linarith only [h,p.cell,p.small.2,p.smooth]

theorem Setup.average (p : Setup F w t R d) (hb : Optics.Constants F.ν B)
    (g : Optics.Range E s) (hh : 0 < h) (hd : h ≤ d/2)
    (hu : Grid.Comparison F.ν C) {U : ℝ}
    (hr : |Grid.raw hb.free (F.t+t) p.radius_pos s| ≤ U) :
    |H F w h t s - codim F.ν (F.t+t) * Grid.raw hb.free (F.t+t) p.radius_pos s| ≤
      total B C U E*d := by
  let a := codim F.ν (F.t+t) * Grid.raw hb.free (F.t+t) p.radius_pos s
  let f := fun z => Pole.reading F w h t s (exp (-F.t) • z)
  have hf : ContinuousOn f cube := by
    let _ : CompactSpace cube := isCompact_iff_compactSpace.mp compact_cube
    exact continuousOn_iff_continuous_domRestrict.mpr
      (continuous_reading hb.free p.smooth p.window h t continuous_const
        (continuous_subtypeVal.const_smul (exp (-F.t))) (fun _ => g.pos.le))
  have hi : IntegrableOn f cube := hf.integrableOn_compact compact_cube
  have hc : IntegrableOn (fun _ => a) cube := continuousOn_const.integrableOn_compact compact_cube
  change |(∫ z in cube, f z)-a| ≤ _
  have he : (∫ _ : Point 2 in cube, a) = a := by rw [setIntegral_const,cube_mass,one_smul]
  rw [← he,← integral_sub hi hc]
  refine (abs_integral_le_integral_abs ..).trans ?_
  have hg : IntegrableOn (fun _ => total B C U E*d) cube :=
    continuousOn_const.integrableOn_compact compact_cube
  refine (integral_mono_ae (hi.sub hc).abs hg ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem compact_cube.measurableSet] with z hz
    exact p.reading hb g (p.center_small hz) hh hd hu hr
  rw [setIntegral_const,cube_mass,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot
end
