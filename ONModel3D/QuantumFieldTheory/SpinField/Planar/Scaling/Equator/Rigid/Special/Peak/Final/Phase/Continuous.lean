module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Phase.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Scalar.Kernel
import Mathlib.Tactic.Positivity

/-! Joint continuity of the derivative in the lattice
phase. The physical source remains supported in a common
compact ball on every compact phase domain. -/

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

open Equator.Quiet.Profile.Insertion (kernel_smooth)

variable {A : Type*} [TopologicalSpace A] [CompactSpace A] [FirstCountableTopology A]
    {c : A → Point 2} {l : A → ℝ}

omit [CompactSpace A] [FirstCountableTopology A] in
theorem length_joint (hl : Continuous l) (hc : Continuous c) (hs : 0 ≤ s) :
    Continuous (Function.uncurry (fun a => Single.length (l a) s (c a))) := by
  have h := (Scalar.continuous_length hl continuous_const (fun _ => hs)).1
  have hv := h.comp (continuous_fst.prodMk (continuous_snd.add (hc.comp continuous_fst)))
  change Continuous (fun p : A × Point 2 => Single.length (l p.1) s (c p.1) p.2)
  simpa only [Function.comp_def,Function.uncurry,Single.length,add_zero] using! hv

omit [CompactSpace A] [FirstCountableTopology A] in
theorem sensor_joint (hl : Continuous l) (hc : Continuous c) (h : ℝ) :
    Continuous (Function.uncurry (fun a => Pole.sensor h (l a) (c a))) :=
  (kernel_smooth h).continuous.comp ((hl.comp continuous_fst).neg.rexp.smul
    (continuous_snd.add (hc.comp continuous_fst)))

omit [FirstCountableTopology A] in
theorem supported (hν : IsFreeBoundaryState betaChi F.ν)
    (hw : 0 < w.f) (hl : Continuous l) (hc : Continuous c) (hs : 0 ≤ s) :
    Continuity.Supported (fun a => Single.field F w (l a) s (c a)) := by
  have hg : Continuous (fun r => Equator.Quiet.Profile.gain F.ν F.t (exp r)) :=
    continuous_iff_continuousAt.mpr fun r => (gain_hasDerivAt_exp hν _ r).continuousAt
  exact (Band.supported hc hw).mul
    (g := fun a y => Equator.Quiet.Profile.gain F.ν F.t (exp (Single.length (l a) s (c a) y)))
    (hg.comp (length_joint hl hc hs))

variable (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hw : 0 < w.f)
include hν hρ hA hw

theorem joint (h : ℝ) (hl : Continuous l) (hc : Continuous c) (hs : 0 ≤ s) :
    Continuous (fun a => entry F w h (l a) s (c a)) := by
  have hL := length_joint hl hc hs
  have hB := sensor_joint hl hc h
  have hf := supported hν hw hl hc hs
  have hi := Continuity.insert hν hρ hA hf hL w.u 0
  have hd := (Continuity.variation hν hf hL hB).field hρ
  have hh := Continuity.differentiated hν hρ hA hf hL hB w.u 0
  exact (Continuity.tilted hρ hf hh).add (Continuity.covariance hρ hf hi hd)

theorem continuous_entry (h t : ℝ) (hs : 0 ≤ s) :
    Continuous (entry F w h t s) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let S := Metric.closedBall x 1
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  have h₁ : ContinuousOn (entry F w h t s) S :=
    continuousOn_iff_continuous_domRestrict.mpr (joint hν hρ hA hw h
      continuous_const continuous_subtypeVal hs)
  exact h₁.continuousAt (Metric.closedBall_mem_nhds x one_pos)

end Phase

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
