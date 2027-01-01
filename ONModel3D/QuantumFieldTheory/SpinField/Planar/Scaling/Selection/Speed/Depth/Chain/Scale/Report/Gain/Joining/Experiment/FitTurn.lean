module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Colocated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.MoveGraph

/-! A fitted pattern has a fitted rotated pattern with exactly the rotated layout, including the boundary rule on digits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
open Selection.Network Selection.Network.Flow
open Selection.Network.Flow.Slot (Mass Room scale)
open Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 point_linear point_linear_apply embed_site site)
open Selection.Letter.Period.Magnetic.Initial.Place (Invariant)
open Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Free (functional functional_finset)
open Selection.Letter.Packet.Field.Annulus.Symmetry (factor)
open Acceleration.Menu (graph fold_apply wordGraph Fits location)
open Calibration.Symmetry
open Calibration.Symmetry.Cube (Same Cover probe push)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Mark.Group (pattern)
open scoped Classical

namespace Price

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {m j n : ℕ}
    {p q : Flow.Pattern} {h : Room F u η γ} {o : F.Tables}
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (Y : Fin 2 → Mass F u)

variable (g : Group3)

theorem location_turn (i : Fin p.size)
    (hp : Clear ((width m:ℝ) • (((scale F j).val/r) • p.point i))) :
    location r (scale F j).val m ((Mark.Group.pattern g p).point i) =
      point_linear g.1 (location r (scale F j).val m (p.point i)) := by
  change location _ _ _ (Recovery.Letter.Restart.Symmetry.point g.1 _) = _
  rw [location,location,picked_turn g.1 hp,Stair.point,Stair.point,map_smul,
    map_smul,point_linear_apply,← embed_site]
  rfl

theorem fit_turn (hp : Fits F u r m j n p)
    (hr : ∀ i, Clear ((width m:ℝ) • (((scale F j).val/r) • p.point i))) :
    ∃ hq : Fits F u r m j n (Mark.Group.pattern g p), Moves hp.layout hq.layout g := by
  have hh : Fits F u r m j n (Mark.Group.pattern g p) := by
    constructor
    · intro i
      rw [location_turn (p := p) g i (hr i),LinearIsometryEquiv.norm_map]
      exact hp.inside i
    intro i k hne
    rw [location_turn (p := p) g i (hr i),location_turn (p := p) g k (hr k),← map_sub,
      LinearIsometryEquiv.norm_map]
    exact hp.apart i k hne
  exact ⟨hh,fun i => (location_turn (p := p) g i (hr i)).symm,fun _ => rfl⟩

def ColorRead (h : Room F u η γ) (o : F.Tables) (Y : Fin 2 → Mass F u) : Prop :=
  ∀ (g : Group3) i, Equivalent h o (push g (Y i)) (g.2.sign i • Y (g.2.perm i))

variable {Y} (hy : ColorRead h o Y)
include hi hy

theorem mixed_turn {O : Flow.Family} (ho : Cube.Cover F u O) (g : Group3)
    (hp : Fits F u r m j n p)
    (hc : ∀ i, Selection.Letter.Period.Magnetic.Recovery.Full.Open hp.layout i)
    (hr : ∀ i, Clear ((width m:ℝ) • (((scale F j).val/r) • p.point i))) :
    mixed Y h o r m j n O (Mark.Group.action ℝ g (Mark.word ℝ (p.at F.ends.unit Frame.unit))) =
      probe h o O (push g (wordGraph h p r m j n Y)) := by
  obtain ⟨hq,hm⟩ := fit_turn g hp hr
  rw [Mark.Group.action_pattern,map_smul,Algebra.algebraMap_self,RingHom.id_apply,
    mixed_word hi Y ho hq,wordGraph,wordGraph,dite_eq_left hq,dite_eq_left hp]
  have h₀ := hm.readings (h := h) hi (Y ∘ p.color)
  rw [h₀ _ ho]
  have hc' (i : Fin p.size) : Selection.Letter.Period.Magnetic.Recovery.Full.Open hq.layout i := by
    constructor
    · rw [← hm.center i,← hm.scale i,LinearIsometryEquiv.norm_map]
      exact (hc i).inside
    intro l hil
    rw [← hm.center i,← hm.center l,← hm.scale i,← hm.scale l,← map_sub,LinearIsometryEquiv.norm_map]
    exact (hc i).apart l hil
  have h₁ := exchange (h := h) hi hc' (fun i => hy g (p.color i))
  simp only [Function.comp_apply]
  erw [h₁ _ ho,(hq.layout.product η h.fit.one h.upper).map_smul_univ
    (fun i => g.2.sign (p.color i)) (fun i => Y (g.2.perm (p.color i))),map_smul]
  rfl

theorem graph_turn [Fintype κ] (hf : ∀ i, Fits F u r m j n (F.ends.inner i))
    (hc : ∀ i z, Selection.Letter.Period.Magnetic.Recovery.Full.Open (hf i).layout z)
    (hr : ClearAt F r) (a : κ → ℝ) (ha : Fixed F a) (g : Group3) :
    Same h o (push g (graph h r m j n Y a)) (graph h r m j n Y a) := by
  intro O ho
  rw [← mixed_column hi Y ho hf a,← ha g]
  simp only [Mark.fill_apply,Mark.column,Frame.lowWord,map_sum,map_smul,
    Algebra.algebraMap_self,RingHom.id_apply,Acceleration.Menu.graph,fold_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (Finset.sum_congr rfl fun z _ =>
    congrArg (_ • ·) (mixed_turn hi hy ho g (hf z) (hc z) (hr m j z)).symm)

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
