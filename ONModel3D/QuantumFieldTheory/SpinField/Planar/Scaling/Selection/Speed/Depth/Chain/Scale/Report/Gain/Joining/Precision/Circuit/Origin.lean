module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Initial

/-! Each initial coefficient only depends on the active column values at the sites of its own support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Filter Finset Network Network.Flow Acceleration
open Acceleration.Bundle (Sheet)
open Acceleration.Support (Space)
open Precision.Seed (choice choice_singleton choice_product_eq assigned splitEquiv
  polynomial initial stamp Inputs jet row row_eval coeff augment augmented along)
open scoped Classical Topology

variable {κ A V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : Frame κ}
    {u r B t : ℝ} {η θ : Wide} {l : ℕ} {X Y : Finset Site}
    (S : Start.Source F u r θ V) (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U : Site → A → Space F (r/2) r {0})
    {v w : V}

theorem chosen_on (c : ↥Y → A) (h : Y.card = l)
    (hv : ∀ x ∈ Y, ∀ a, J x a v = J x a w) :
    (choice S J c).chosen Y l h (fun _ => v) = (choice S J c).chosen Y l h (fun _ => w) := by
  have hh {n : ℕ} (e : Fin n ≃ ↥Y) :
      (choice S J c).product e (fun _ => v) = (choice S J c).product e (fun _ => w) := by
    rw [choice_product_eq,choice_product_eq]
    exact congrArg ((Start.layout F S.pos le_rfl e).product θ S.protect S.small)
      (funext fun i => hv _ (e i).property (c (e i)))
  cases l with
  | zero => exact hh (equivFinOfCardEq h).symm
  | succ l =>
    cases l with
    | zero =>
      obtain ⟨x,rfl⟩ := card_eq_one.mp h
      rw [choice_singleton,choice_singleton,hv x (mem_singleton_self x)]
    | succ l => exact hh (Register.sorted Y _ h)

theorem assigned_on (hy : Y ⊆ X) (h : Y.card = l) (c : ↥X → A)
    (hv : ∀ x ∈ X, ∀ a, J x a v = J x a w) :
    assigned S J U hy h c (fun _ => v) = assigned S J U hy h c (fun _ => w) := by
  let d := splitEquiv A hy c
  exact congrArg (Precision.Seed.Append.extend θ S.pos S.lower hy
    (Precision.Seed.background S U (Precision.Seed.rest (X \ Y)) d.2))
    (chosen_on S J d.1 h (fun x hx => hv x (hy hx)))

theorem initial_on (c : ↥X → A) (hv : ∀ x ∈ X, ∀ a, J x a v = J x a w) (l m : ℕ) :
    Precision.Seed.initial S J U c l m (fun _ => v) = Precision.Seed.initial S J U c l m (fun _ => w) := by
  unfold Precision.Seed.initial
  split
  · rw [polynomial,_root_.sum_apply,_root_.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    have hi := mem_powersetCard.mp i.property
    exact congrArg (stamp F u r X i.val) (assigned_on S J U hi.1 hi.2 c hv)
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
