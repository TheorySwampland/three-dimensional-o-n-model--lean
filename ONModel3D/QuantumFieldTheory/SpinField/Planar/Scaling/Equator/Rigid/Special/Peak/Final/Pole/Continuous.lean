module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Continuity.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Step.Endpoint

/-! On a fixed positive band the optical field and
the translated probe are jointly continuous. Integrate the
corresponding expectation over the compact phase cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Pole

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Equator.Quiet.Profile.Insertion (kernel_smooth)
open Equator.Quiet.Profile (gain)
open Source.Lattice (joint_field joint_mean)
open Construction.Response.Cell (cube compact_cube)

theorem continuous_reading {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [FirstCountableTopology A] (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hw : 0 < w.f) (h t : ℝ) {s : A → ℝ} {c : A → Point 2}
    (hs : Continuous s) (hc : Continuous c) (hp : ∀ a, 0 ≤ s a) :
    Continuous (fun a => reading F w h t (s a) (c a)) := by
  let L (a : A) := Single.length t (s a) (c a)
  let f (a : A) := Single.field F w t (s a) (c a)
  have hy : Continuous (fun p : A × Point 2 => exp (-t) • (p.2+c p.1)) :=
    (continuous_snd.add (hc.comp continuous_fst)).const_smul (exp (-t))
  have hq : Continuous (fun p : A × Point 2 => Q (s p.1) (exp (-t) • (p.2+c p.1))) :=
    (hs.comp continuous_fst).mul ((Equator.Quiet.Sphere.smooth_radius.continuous.div_const _).comp hy)
  have hL : Continuous (Function.uncurry L) :=
    continuous_const.add ((continuous_const.add hq).log (fun p => (D_pos (hp p.1) _).ne'))
  have hg : Continuous (fun r => gain F.ν F.t (exp r)) :=
    continuous_iff_continuousAt.mpr fun r => (gain_hasDerivAt_exp hν _ r).continuousAt
  have hf : Continuity.Supported f := (Band.supported hc hw).mul
    (g := fun a x => gain F.ν F.t (exp (L a x))) (hg.comp hL)
  have hb : Continuous (Function.uncurry (fun a => sensor h t (c a))) :=
    (kernel_smooth h).continuous.comp hy
  exact (Continuity.tilted hρ hf ((Continuity.variation hν hf hL hb).field hρ)).neg

theorem continuous_H (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hw : 0 < w.f) (h t x : ℝ) :
    ContinuousOn (H F w h t) (Peak.Exchange.band x) := by
  let S := Peak.Exchange.band x
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : CompactSpace cube := isCompact_iff_compactSpace.mp compact_cube
  refine continuousOn_iff_continuous_domRestrict.mpr
    (Continuity.integrate (μ := volume)
      (f := fun (a : S) z => reading F w h t a (exp (-F.t) • z)) compact_cube ?_)
  exact continuous_reading hν hρ hw h t (continuous_subtypeVal.comp continuous_fst)
    ((continuous_subtypeVal.comp continuous_snd).const_smul (exp (-F.t)))
    (fun p => (exp_pos _).le.trans p.1.property.1)

end Pole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
