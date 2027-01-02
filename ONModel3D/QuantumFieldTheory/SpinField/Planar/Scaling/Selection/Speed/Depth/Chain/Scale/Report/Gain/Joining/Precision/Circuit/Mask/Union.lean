module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Mask.Part

/-! Merge an arbitrary disjoint list of marked components without counting irrelevant letters as inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Mask

open Finset Acceleration
open Register (Packet)
open Circuit.Action (Port)
open Board (vacant)
open scoped Classical
variable {H : ℝ} {B X Y V W U : Finset Site} {D E : Finset (Finset Site)}
    {x : Site} {p : Port}

set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] {A : I → Finset Site} {R : I → Finset (Finset Site)}

theorem active {x : Site} :
    x ∈ Register.support (univ.biUnion R) ↔ ∃ i, x ∈ Register.support (R i) := by
  simp only [Register.support,biUnion_biUnion,mem_biUnion,mem_univ,true_and]

theorem together (ht : ∀ i, Tracks (A i) ∅ (R i)) :
    Tracks (univ.biUnion A) ∅ (univ.biUnion R) := by
  refine ⟨empty_subset _,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := active.mp hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,(ht i).active hi⟩
  intro X hX
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hX
  exact (ht i).inhabited X hi

theorem merge (ht : ∀ i, Tracks (A i) ∅ (R i))
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    (univ.biUnion fun i => part (A i) ∅ (R i)) =
      part (univ.biUnion A) ∅ (univ.biUnion R) := by
  ext p
  cases p with
  | old => simp
  | group X => simp
  | letter x =>
    simp only [mem_biUnion,mem_univ,true_and,letter,notMem_empty,not_false_eq_true,active]
    constructor
    · rintro ⟨i,hi,hx⟩
      refine ⟨⟨i,hi⟩,?_⟩
      rintro ⟨j,hj⟩
      by_cases e : i = j
      · subst j; exact hx hj
      exact disjoint_left.mp (hd i j e) hi ((ht j).active hj)
    rintro ⟨⟨i,hi⟩,hn⟩
    exact ⟨i,hi,fun hx => hn ⟨i,hx⟩⟩

theorem plain (A : I → Finset Site) :
    (univ.biUnion fun i => (A i).image Port.letter) =
      (univ.biUnion A).image Port.letter := by
  ext z
  simp only [mem_biUnion,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,x,hx,rfl⟩
    exact ⟨x,⟨i,hx⟩,rfl⟩
  rintro ⟨x,⟨i,hx⟩,rfl⟩
  exact ⟨i,x,hx,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Mask
end
