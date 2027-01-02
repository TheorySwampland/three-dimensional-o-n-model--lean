module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Extend

/-! The marked initial configuration contains exactly its selected inputs and the original passive letters. This includes the singleton and empty activation sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

open Precision.Circuit.Action (Uses)
open Precision.Circuit
open Scaling.Selection.Letter.Period.Magnetic
open Initial.Place (act)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {a : Space F u r X} {b : Space F v r Y}
    {p q : Site → Space F (r/2) r {0}}
set_option maxHeartbeats 950000

variable (S : Start.Source F u r η E)
    (J : Site → A → E →L[ℝ] Space F (r/2) r {0})
    (W : Site → A → Space F (r/2) r {0}) (d : E)

theorem Arranged.background (e : Fin k ≃ ↥X) (c : ↥X → A)
    (he : ∀ i : ↥X, W i.val (c i) = p i.val) :
    Arranged η p (Precision.Seed.background S W e c) := by
  rw [Precision.Seed.background]
  simp_rw [he]
  exact Arranged.layout η p e S.pos le_rfl S.protect S.small

theorem Arranged.choice (c : ↥X → A) (hk : X.card = k)
    (he : ∀ i : ↥X, J i.val (c i) d = p i.val) :
    Arranged η p ((Precision.Seed.choice S J c).chosen X k hk (fun _ => d)) := by
  cases k with
  | zero =>
    rw [Start.Source.chosen,choice_product_eq]
    exact Arranged.background S (fun i a => J i a d) _ c he
  | succ k =>
    cases k with
    | zero =>
      obtain ⟨s,rfl⟩ := card_eq_one.mp hk
      rw [choice_singleton,he ⟨s,mem_singleton_self s⟩]
      exact Arranged.single η p s
    | succ k =>
      rw [Start.Source.chosen,choice_product_eq]
      exact Arranged.background S (fun i a => J i a d) _ c he

theorem Arranged.assigned (c : ↥X → A) (hz : Z ⊆ X) (hk : Z.card = k)
    (he : ∀ i : ↥X, (if i.val ∈ Z then J i.val (c i) d else W i.val (c i)) = p i.val) :
    Arranged η p (Precision.Seed.assigned S J W hz hk c (fun _ => d)) := by
  have ha : ∀ i : ↥Z, J i.val ((splitEquiv A hz c).1 i) d = p i.val := by
    intro i
    have h := he ⟨i.val,hz i.property⟩
    rw [ite_eq_left i.property] at h
    exact h
  have hb : ∀ i : ↥(X \ Z), W i.val ((splitEquiv A hz c).2 i) = p i.val := by
    intro i
    have h := he ⟨i.val,(mem_sdiff.mp i.property).1⟩
    rw [ite_eq_right (mem_sdiff.mp i.property).2] at h
    exact h
  have hd : Disjoint Z (X \ Z) := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  have hu : Z ∪ (X \ Z) = X := union_sdiff_of_subset hz
  exact (Arranged.choice S J d _ hk ha).glue (Arranged.background S W (rest _) _ hb)
    hd hu (room S.pos S.lower hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
