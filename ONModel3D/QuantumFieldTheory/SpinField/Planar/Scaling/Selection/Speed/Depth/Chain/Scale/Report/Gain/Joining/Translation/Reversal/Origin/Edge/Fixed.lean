module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Design
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Mass

/-! Sum over the exact alphabet products on the prescribed subset, including the empty word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source drop width_lower)
open Precision
open Precision.Seed (Bare Mark Inputs)
open scoped Classical Topology

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ : Wide} {u r B : ℝ} {X : Finset Site}
    (D : Bare F u r X η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)

variable {A : Type} [Fintype A]
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ) (c : ↥X → A)


open Acceleration.Support (point unit)
open Acceleration.Start (includeCell includeCell_point)
open Joining.Translation.Reversal.Origin (room extend_eq subword)
open Joining.Precision.Circuit.Board (RoomFor)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (empty_join)
set_option maxHeartbeats 1100000

variable {R : Finset Site} (h : R ⊆ X) (p : ↥R → A)

theorem summed_background (hi : ∀ i, ∑ a, U i a = point θ (unit F (r/2) r {0})) :
    (∑ c, prescribe h p c • Seed.background S U (Seed.rest X) c) =
      (Acceleration.Start.layout F S.pos le_rfl (Seed.rest X)).product θ S.protect S.small
        (fun i => fixedLetter U p θ (Seed.rest X i).val) := by
  let M := (Acceleration.Start.layout F S.pos le_rfl (Seed.rest X)).product θ S.protect S.small
  let z := fun i => selectLetter U p (Seed.rest X i).val
  have he : (fun i => fixedLetter U p θ (Seed.rest X i).val) = fun i => ∑ a, z i a :=
    funext fun _ => (selected_sum U p hi _).symm
  rw [he,M.map_sum z]
  refine Fintype.sum_equiv (Seed.orderEquiv A (Seed.rest X)) _ _ fun c => ?_
  exact (selected_background S U c h p).symm

theorem fixed_background (hi : ∀ i, ∑ a, U i a = point θ (unit F (r/2) r {0})) :
    ∑ c, prescribe h p c • initialGraph S U c =
      includeCell F r S.lower (Subset.rfl : X ⊆ X)
        ((Acceleration.Start.layout F S.pos le_rfl (Seed.rest X)).product θ S.protect S.small
          (fun i => fixedLetter U p θ (Seed.rest X i).val)) := by
  rw [← summed_background S U h p hi,map_sum]
  exact sum_congr rfl fun c _ => (map_smul _ _ _).symm

theorem mass_vacant {b : Wide} (hb : b.val < θ.val)
    (hi : ∀ i, ∑ a, U i a = point θ (unit F (r/2) r {0})) :
    mass S U hb (fun _ : ↥X → A => 1) = point b (unit F u r X) := by
  simp only [mass,one_smul,initialGraph,← map_sum,Seed.background_sum S U (Seed.rest X) hi]
  rw [includeCell_point,Acceleration.Start.drop_point]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
