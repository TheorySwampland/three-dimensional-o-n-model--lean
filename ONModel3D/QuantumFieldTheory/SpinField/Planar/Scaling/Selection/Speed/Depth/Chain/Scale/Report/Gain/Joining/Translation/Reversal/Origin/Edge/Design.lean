module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Rest

/-! A test that prescribes letters on a fixed subset replaces the other initial slots by the vacuum. This is a multilinear identity before evaluation. -/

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

def prescribe (c : ↥X → A) : ℝ :=
  if subword h c = p then 1 else 0

def selectLetter (i : Site) (a : A) :=
  if hi : i ∈ R then if a = p ⟨i,hi⟩ then U i a else 0 else U i a

def fixedLetter (θ : Wide) (i : Site) :=
  if hi : i ∈ R then U i (p ⟨i,hi⟩) else point θ (unit F (r/2) r {0})

theorem selected_sum (hi : ∀ i, ∑ a, U i a = point θ (unit F (r/2) r {0})) (j : Site) :
    ∑ a, selectLetter U p j a = fixedLetter U p θ j := by
  by_cases hj : j ∈ R
  · simp only [selectLetter,fixedLetter,dite_eq_left hj]
    rw [sum_eq_single_of_mem (p ⟨j,hj⟩) (mem_univ _)]
    · rw [ite_eq_left rfl]
    exact fun _ _ ha => ite_eq_right ha
  simp only [selectLetter,fixedLetter,dite_eq_right hj,hi j]

omit [Fintype A] in
theorem selected_background :
    Seed.background S (selectLetter U p) (Seed.rest X) c =
      prescribe h p c • Seed.background S U (Seed.rest X) c := by
  by_cases he : subword h c = p
  · rw [prescribe,ite_eq_left he,one_smul]
    unfold Seed.background
    refine congrArg _ (funext fun i => ?_)
    rw [selectLetter]
    split
    · rename_i hi
      exact ite_eq_left (congrFun he ⟨_,hi⟩)
    rfl
  rw [prescribe,ite_eq_right he,zero_smul]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  obtain ⟨i,hi⟩ := (Seed.rest X).surjective ⟨j.val,h j.property⟩
  unfold Seed.background
  apply ContinuousMultilinearMap.map_coord_zero _ i
  rw [hi,selectLetter,dite_eq_left j.property]
  exact ite_eq_right hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
