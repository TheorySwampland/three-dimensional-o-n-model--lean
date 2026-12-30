module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Taylor

/-! The scale measured at the center fits inside the physical
window of both trajectories, including their next updates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual

open Asymptotics Filter Reference Meet Meet.Trajectory
open Chain.Scale.Report (Track gap)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b m : ℕ} {K : Channel b A} {u : Letters A}
    {l : Filter ℕ} {w : ℕ → ℝ} {D : Detector A X} {κ : ℝ}
    {p z : ℕ → ℤ → Letters A}

theorem position_entries (ht : Track l w K u z κ) (i : Position l w) (S : Finset Site)
    (x : ↥S → A) :
    Tendsto (fun s => entries (z s (i.val s)) S x) l (𝓝 (entries u S x)) := by
  obtain ⟨C,_,hc⟩ := i.size
  apply tendsto_iff_eventually.mpr
  intro P hP
  filter_upwards [hc,eventually_comap.mp ((ht.limit C S x).eventually hP)] with s hs he
  exact he ⟨s,i.val s,hs⟩ rfl

theorem fixed_entries (ht : Track l w K u z κ) (hw : PositiveScale l w) (i : ℤ)
    (S : Finset Site) (x : ↥S → A) :
    Tendsto (fun s => entries (z s i) S x) l (𝓝 (entries u S x)) :=
  position_entries ht (Position.fixed hw i) S x

theorem position_detector (ht : Track l w K u z κ) (D : Detector A X) (i : Position l w) :
    Tendsto (fun s => D.read (z s (i.val s))) l (𝓝 (D.read u)) :=
  (D.continuous_eval.tendsto _).comp (tendsto_pi_nhds.mpr fun S =>
    tendsto_pi_nhds.mpr (position_entries ht i S))

namespace Linked

variable (h : Linked l w m K u κ D p z)

include h

theorem positive : PositiveScale l (size D p z w m) := by
  let i := Position.fixed h.speed 0
  exact (Meet.Small.of_readings (position_detector h.target D i)
    (position_detector h.source D i) h.speed.zero (h.speed.pos.mono fun _ a => a.le)).positive
      h.speed.pos h.depth

theorem length : window (size D p z w m) =O[l] window w := by
  apply IsBigO.of_bound (m : ℝ)
  filter_upwards [h.positive.large,h.speed.large,
    Chain.Scale.Report.length_bound h.speed h.depth one_pos (gap D p z)] with s ha hw hs
  rw [Real.norm_of_nonneg (zero_le_one.trans ha),Real.norm_of_nonneg (zero_le_one.trans hw)]
  rwa [Reference.Compare.length,one_mul,one_mul] at hs

theorem updates (i : Position l (size D p z w m)) :
    ∀ᶠ s in l, K.push (p s (i.val s)) = p s (i.val s+1) ∧
      K.push (z s (i.val s)) = z s (i.val s+1) := by
  let next := i.next h.positive
  have hp := h.target.previous_push h.speed h.length next
  have hz := h.source.previous_push h.speed h.length next
  simpa only [next,Position.next,add_sub_cancel_right] using hp.and hz

end Linked

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual
end
