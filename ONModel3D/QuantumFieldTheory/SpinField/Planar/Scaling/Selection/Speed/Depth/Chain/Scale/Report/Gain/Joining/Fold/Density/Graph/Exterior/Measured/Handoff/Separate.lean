module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Census
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Distant
import Mathlib.Tactic.Linarith

/-! On a remote shell, every protected item of the old family lies outside the insertion ball. Neither a change of magnetic unit nor an opening occurs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff

open Finset Network
open Network.Flow (Frame Sphere Fit Tuning Hulled Legal)
open Flow.Mark (Book Space Leg token)
open WordJet (Direction testNorm)
open QFTInfra.Foundation (Point radius)
open Reconcile.Dynamic (dual state)
open scoped Classical Matrix Topology

variable {κ : Type} {F : Frame κ} {q g : Sphere} {N : Tuning κ} {v : Flow.Family}
    {n k j m P : ℕ} {b : Book κ} {L : Space Direction →ₗ[Direction] Direction}

def Separate (F : Frame κ) (v : Flow.Family) (q : Sphere) : Prop :=
  ∀ i, q.2.val + F.protect * (v.2 i).last F.ratio.val < radius ((v.2 i).center-q.1)

theorem separate (hf : Fit F) (hm : Flow.Room.Margins F N)
    (hs : ∀ i, Flow.Room.LocalAt F.protect F.ratio.val g (v.2 i))
    (hz : Flow.Room.Beyond F N g q.1)
    (hq : 16*q.2.val ≤ radius (q.1-g.1)) : Separate F v q := by
  intro i
  have ht := (mul_le_mul_of_nonneg_right (hm.hollow_two hf) g.2.property.le).trans hz.lower
  have hh := hs i
  unfold Flow.Room.LocalAt at hh
  linarith only [hh,ht,hq,Flow.Room.triangle q.1 (v.2 i).center g.1,
    Flow.radius_flip q.1 (v.2 i).center,Flow.Room.radial_pos q.1 g.1]

variable (h : Separate F v q) (hf : Fit F)
include h

theorem Separate.clear (hv : Flow.Room.Proper F v)
    (hq : ∃ a : ℤ, q.2.val = F.period^a) : Flow.Room.ClearAt F v q :=
  ⟨hv.legal,hv.tuned,hq,fun i => .inl (h i)⟩

include hf in
theorem Separate.count : Term.count F (v,q) = 0 := by
  change (Flow.sift (Flow.Touches F.protect) q v).1 = 0
  rw [Flow.Room.sift_card]
  refine sum_eq_zero fun i _ => ite_eq_right ?_
  intro hi
  have h₁ := (v.2 i).first_le F.ratio_ge
  have h₂ : radius (q.1-(v.2 i).center) ≤ F.protect*(v.2 i).first + q.2.val := hi.2
  linarith only [h₂,h i,mul_le_mul_of_nonneg_left h₁ (Flow.Room.of_fit hf).pos.le,
    Flow.radius_flip q.1 (v.2 i).center]

include hf in
theorem Separate.free : Flow.Room.tag (v,q) ∉ F.blocked := by
  rintro ⟨a,ha,hb⟩
  change Flow.IsMark v a at ha
  obtain ⟨i,hi⟩ := Flow.Room.slot_index ha
  have hm := (Flow.Room.mark_at F.ratio ha).bounds (Flow.Room.of_fit hf)
  rw [hi] at hm
  have h₀ : radius (q.1-(Flow.markSphere F.ratio v a).1) - q.2.val ≤
      F.protect*(Flow.markSphere F.ratio v a).2.val := hb.2
  rw [← hm.1,Flow.radius_flip] at h₀
  linarith only [h i,h₀,mul_le_mul_of_nonneg_left hm.2.2.1 (Flow.Room.of_fit hf).pos.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff
end
