module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Sheet

/-! The sector of translation invariant arrays is closed.
Its singleton projection is constant and every constant
singleton field has an invariant extension by zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle

open Filter
open scoped Topology


open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r A : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
open Support (displace slide shift_one)
open Register (shift_card)
variable {z : Site} {Y : Finset Site}

def homogeneous (F : Frame κ) (u r A : ℝ) : AddSubgroup (Activity F u r) where
  carrier := {w | ∀ (z : Site) (X Y : Finset Site) (e : Register.shift z X = Y),
    view F u r A Y w = displace e (view F u r A X w)}
  zero_mem' := by intro z X Y e; simp only [ContinuousLinearMap.map_zero]
  add_mem' := by
    intro w v hw hv z X Y e
    rw [map_add,map_add,map_add,hw z X Y e,hv z X Y e]
  neg_mem' := by
    intro w hw z X Y e
    simp only [ContinuousLinearMap.map_neg,hw z X Y e]

theorem homogeneous_closed : IsClosed (homogeneous F u r A : Set (Activity F u r)) := by
  change IsClosed {w | ∀ (z : Site) (X Y : Finset Site) (e : Register.shift z X = Y),
    view F u r A Y w = displace e (view F u r A X w)}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun X => isClosed_iInter fun Y =>
    isClosed_iInter fun e => isClosed_eq (view F u r A Y).continuous
      ((displace e).continuous.comp (view F u r A X).continuous)

theorem homogeneous_project (w : Activity F u r) (hw : w ∈ homogeneous F u r A) :
    w.1 ∈ flat Site (Mass F u) := by
  intro i j
  have he (z x : Site) : w.1 (z+x) = w.1 x := by
    have ht := hw z _ _ (shift_one z x)
    rw [view_one,view_one,displace_move] at ht
    have hh := congrArg (home (z+x)) ht
    simpa only [home_move,Support.toSlot_single] using hh
  simpa only [sub_add_cancel] using he (i-j) j

theorem homogeneous_enlarge : Enlarges (flat Site (Mass F u)) (homogeneous F u r A) where
  project := homogeneous_project
  inject := by
    intro w hw z X Y e
    by_cases hx : X.card = 1
    · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hx
      have hy : {z+x} = Y := (shift_one z x).symm.trans e
      subst hy
      rw [view_one,view_one,displace_move]
      exact congrArg (Start.move F u r (z+x)) (congrArg (Support.toSingle r) (hw _ _))
    have hy : Y.card ≠ 1 := by rwa [← e,shift_card]
    rw [view_zero hx,view_zero hy,map_zero]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end
