module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Continuity.Path

/-! Near the omitted sensor pole the whole integrand
vanishes. Glue the active and inactive closed parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Continuity

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame cut cut_compact cut_smooth)
open Critical NonGaussian Stress.Fixed Source.Motion Source.Lattice
open scoped Topology

variable {A : Type*} [TopologicalSpace A] {t s u : A → ℝ} {x : A → Point 2}
    {F : Frame} {w : Window} {h n : ℝ}

theorem weighted {g : A → ℝ}
    (ht : Continuous t) (hs : Continuous s) (hx : Continuous x)
    (hu : Continuous u) (hp : ∀ a, 0 < s a) (hr : ∀ a, 0 ≤ u a)
    (hn : 0 ≤ n) (hd : h ≤ exp (-n))
    (hk : ContinuousOn g {a | h ≤ ‖atPoint (s a) (x a)‖}) :
    Continuous (fun a => outer (t a) (s a) n (x a) (u a) * g a) := by
  have ho : Continuous (fun a => outer (t a) (s a) n (x a) (u a)) :=
    continuous_iff_continuousAt.mpr fun a => outer_limit (ht.tendsto a) (hs.tendsto a)
      (hx.tendsto a) (hu.tendsto a) (hp a) (hr a) n
  let Z := {a | h ≤ ‖atPoint (s a) (x a)‖}
  let Y := {a | ‖atPoint (s a) (x a)‖ ≤ h}
  have hq : Continuous (fun a => atPoint (s a) (x a)) := hs.sqrt.neg.smul hx
  have hc : IsClosed Z := isClosed_le continuous_const hq.norm
  have he : IsClosed Y := isClosed_le hq.norm continuous_const
  have hu' : univ = Z ∪ Y := Set.eq_univ_of_forall (s := Z ∪ Y)
    (fun a => le_total h ‖atPoint (s a) (x a)‖) |>.symm
  rw [← continuousOn_univ,hu',continuousOn_union_iff_of_isClosed hc he]
  constructor
  · exact ho.continuousOn.mul hk
  refine (continuousOn_const (c := (0:ℝ))).congr fun a ha => ?_
  have hz : Source.Cap.window n (atPoint (s a) (x a)) = 0 :=
    by_contra fun he => (active_gap hn hd he).not_ge ha
  rw [outer,hz,zero_mul,zero_mul]

theorem integrand [CompactSpace A] [FirstCountableTopology A]
    (ht : Continuous t) (hs : Continuous s) (hx : Continuous x)
    (hu : Continuous u) (hp : ∀ a, 0 < s a) (hr : ∀ a, 0 ≤ u a)
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hf : 0 < w.f) (hn : 0 ≤ n) (hh : 0 < h) (hd : h ≤ exp (-n)) (ε : ℝ) :
    Continuous (fun a => outer (t a) (s a) n (x a) (u a) *
      moment F w (t a) (s a) ε h (x a) (u a)) := by
  refine weighted ht hs hx hu hp hr hn hd ?_
  let Z := {a | h ≤ ‖atPoint (s a) (x a)‖}
  have hq : Continuous (fun a => atPoint (s a) (x a)) := hs.sqrt.neg.smul hx
  have hc : IsClosed Z := isClosed_le continuous_const hq.norm
  let _ : CompactSpace Z := isCompact_iff_compactSpace.mp hc.isCompact
  rw [continuousOn_iff_continuous_domRestrict]
  exact moment_continuous (ht.comp continuous_subtypeVal) (hs.comp continuous_subtypeVal)
    (hx.comp continuous_subtypeVal) (hu.comp continuous_subtypeVal) (fun a : Z => hp a)
    hh (fun a : Z => a.property) hν hρ hA hf ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Continuity
end
