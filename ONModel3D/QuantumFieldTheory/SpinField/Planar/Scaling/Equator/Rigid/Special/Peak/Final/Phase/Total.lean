module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Phase.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Continuity.Integral
import Mathlib.Tactic.Positivity

/-! Identification of the integrated derivative on
the right side of the scalar Ward estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Phase

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Construction.Mesh
open Construction.Response.Cell (cube compact_cube cube_mass)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (siteAt site_measurable)

variable {z : Site} {x : Point 2} {L : ℝ}

open StatisticalMechanics

def rate (F : Frame) (w : Window) (h t s : ℝ) (c : Point 2) :=
  ∑ z ∈ box (F.extent w.L), F.clip w.L z * entry F w h t s (c+F.position z)

def averaged (F : Frame) (w : Window) (h t s : ℝ) :=
  ∫ x, test F w.L x * entry F w h t s x

variable (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hw : 0 < w.f)
include hν hρ hA hw

theorem rate_joint {A : Type*} [TopologicalSpace A] [CompactSpace A] [FirstCountableTopology A]
    {c : A → Point 2} {l : A → ℝ}
    (h : ℝ) (hl : Continuous l) (hc : Continuous c) (hs : 0 ≤ s) :
    Continuous (fun a => rate F w h (l a) s (c a)) :=
  continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (joint hν hρ hA hw h hl (hc.add continuous_const) hs)

theorem averaged_eq (h t : ℝ) (hs : 0 ≤ s) (hL : 0 < w.L) :
    Integrable (fun x => test F w.L x * entry F w h t s x) ∧
      averaged F w h t s = ∫ y in cube, rate F w h t s (offset F y) :=
  partition F hL (continuous_entry hν hρ hA hw h t hs)

theorem averaged_continuous (h : ℝ) (hs : 0 ≤ s) (hL : 0 < w.L) :
    ContinuousOn (fun t => averaged F w h t s) (Icc (0:ℝ) 1) := by
  let S := Icc (0:ℝ) 1
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : CompactSpace cube := isCompact_iff_compactSpace.mp compact_cube
  have hi := Continuity.integrate (μ := volume)
    (f := fun (t : S) y => rate F w h t s (offset F y)) compact_cube
    (rate_joint hν hρ hA hw h (continuous_subtypeVal.comp continuous_fst)
      ((continuous_subtypeVal.comp continuous_snd).const_smul (exp (-F.t))) hs)
  exact continuousOn_iff_continuous_domRestrict.mpr
    (hi.congr fun a => (averaged_eq hν hρ hA hw h a hs hL).2.symm)

end Phase

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
