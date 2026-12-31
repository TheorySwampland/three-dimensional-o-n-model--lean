module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Reading

/-! Identify all the slopes of a two-dimensional family by
passing one linear identity through a common physical filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Optics (intensity window Whole)
open Motion (SmoothTest)
open Critical
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C d : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame} {y : Point 2}
    {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {L D V W : Point 2 → ℝ}

variable (h : Cloud.Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2)

include h hρ

theorem sensor_limit (hp : Whole (intensity d L)) (hl : ContDiff ℝ 1 L) (hy : y ≠ 0)
    (hd : SmoothTest D) :
    Tendsto (fun i => sensor (F i) (a i) (l i) d L D y i) u (𝓝 (variation A φ d L D y)) := by
  have hs := sites h hρ hl.continuous hy
  obtain ⟨R,hR⟩ := hd.2
  have hd' : ContDiff ℝ 1 D := hd.1.of_le (by simp)
  obtain ⟨κ,hκ,B,hc⟩ := path h.setup.large hs.center (D := fun _ : ℝ => D)
    (s := 0) (x := 0) (t := 0) tendsto_const_nhds tendsto_const_nhds hp hl
    (hd'.comp contDiff_snd) (Eventually.of_forall fun _ => hR)
  have hm : Tangent.Trace u F (fun i => Lattice.siteAt (F i) y) (fun _ => D) y D :=
    ⟨tendsto_const_nhds,(hd'.continuous.tendsto y).comp hs.center⟩
  have hj : Tangent.Base u F (fun i => Lattice.siteAt (F i) y) B (window (intensity d L)) (intensity d L) :=
    ⟨by simpa only [Expansion.affine,zero_smul,add_zero] using hc.applied (t := 0) (by simp),
      hc.start,hc.zero,hc.endpoint⟩
  exact (Tangent.effect_limit h A hs hκ hc).add (Tangent.derivative h A hs hj hm)

theorem linear (hA : ∀ᶠ i in u, IsBoundedObservable (F i).A)
    (hp : Whole (intensity d L)) (hl : ContDiff ℝ 1 L) (hy : y ≠ 0)
    (hv : SmoothTest V) (hw : SmoothTest W) (s t : ℝ) :
    variation A φ d L (s • V + t • W) y =
      s * variation A φ d L V y + t * variation A φ d L W y := by
  have hs := (sensor_limit h A hρ hp hl hy hv).const_mul s
  have ht := (sensor_limit h A hρ hp hl hy hw).const_mul t
  refine tendsto_nhds_unique (sensor_limit h A hρ hp hl hy ((hv.mul s).add (hw.mul t)))
    ((hs.add ht).congr' ?_)
  filter_upwards [hA,h.setup.smooth] with i hi hi'
  exact (sensor_linear hi' hi hl.continuous hv.1.continuous hw.1.continuous _ _ _ _ _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface
end
