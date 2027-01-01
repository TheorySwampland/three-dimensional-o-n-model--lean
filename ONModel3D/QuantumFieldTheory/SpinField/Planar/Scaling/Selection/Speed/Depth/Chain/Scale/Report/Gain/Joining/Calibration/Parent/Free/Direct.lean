module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free.Node
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Restore

/-! Read the free graph through its actual outer frame.
The integer enumeration is eliminated by the active-zone bijection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free

open Finset Network Network.Flow Acceleration Function
open Letter.Period.Magnetic
open Report (zone)
open Slot (Local Mass point Room)
open Cluster (Scheme)
open Initial (Tested)
open Symmetry.Cube (probe delayed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ t γ : ℝ} {m n : ℕ} {η : Wide}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (z : Site) (h : Room F u η γ) (o : F.Tables) (b : Gap.Physical.Block F m u t)
    {O : Family} (hO : Symmetry.Cube.Cover F u O)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))

include hO hi

theorem location (x : ↥(zone m t) → Local F u) :
    b.test η h.fit.one (probe h o (delayed F (l.index+1) O)) (fun j => point η (x j)) =
      view h o g.room z O r (build g l η z (zone m t)
        (point η ∘ (x ∘ index z (zone m t)))) := by
  rw [point_build,view_point]
  change probe h o _ (b.build η h.fit.one (fun j => point η (x j))) = _
  rw [b.point_build,← delay h o _ hO hi,Gap.Fan.outer,ContinuousLinearMap.comp_apply,
    ← shrink l h g.room,narrow,Zoom.move_point,widen_point]
  exact Symmetry.Cube.permutes h o hO hi _ _ (joined g l z b x).symm

theorem direct (W : ↥(zone m t) → Mass F u) :
    b.test η h.fit.one (probe h o (delayed F (l.index+1) O)) W =
      view h o g.room z O r (build g l η z (zone m t) (W ∘ index z (zone m t))) := by
  let e := index z (zone m t)
  let T := probe h o (delayed F (l.index+1) O)
  have ht : Tested T := ⟨_,fun _ => rfl⟩
  have hid : Gap.Array.Identifies (Initial.Tested (Ω := Local F u)) (point η) :=
    fun _ _ ha hb => ha.ext_point η hb
  have hh := tested g l η z (zone m t) (view_tested (r := r) h o g.room z O)
  refine Gap.Array.verify (f := e) (e := (0 : Mass F u)) hid
    (b.tested (η := η) h.fit.one ht) hh e.injective ?_ W ?_
  · intro X _ hx
    choose x he using hx
    have hk : X = (fun i => point η ((x ∘ e.symm) i)) := by
      funext j
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [he,comp_apply,Equiv.symm_apply_apply]
    rw [hk]
    exact location g l z h o b hO hi _
  intro i he
  exact (he (e.surjective i)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free
end
