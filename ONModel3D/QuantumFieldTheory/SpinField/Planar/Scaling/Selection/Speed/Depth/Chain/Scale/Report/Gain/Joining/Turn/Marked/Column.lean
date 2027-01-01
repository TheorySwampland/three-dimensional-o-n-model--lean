module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked.Append
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Aligned.Activity

/-! Each selected or stationary column follows its own letter. The two enumerations are compared through the true spatial bijection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked


open Finset
open scoped Classical
open Network Network.Flow Acceleration Acceleration.Start
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item)
open Slot (price)
open Support (Fiber)
open Precision.Seed (Bare Mark)
open Precision.Seed.Bare (track)

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {η θ a : Wide}
    {X Y : Finset Site} {g : Group3}
    {D : Bare F u r X η θ B} {E : Bare F u r Y η θ B}
    {n k : ℕ}

open Support (Space)
open Precision.Seed (choice background choice_singleton choice_product_eq splitEquiv
  assigned rest polynomial initial augmented activity augment)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Recovery.Letter.Restart.Symmetry (point_linear embed_site point_linear_apply)
variable {X' Y' : Finset Site} {l l' : ℕ}
    {A V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Source F u r θ V)
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U : Site → A → Space F (r/2) r {0}) (v : V)
    {c : ↥X → A} {c' : ↥Y → A} {β : Group3 →* Equiv.Perm A}
    (e : X.image (site g.1) = Y)
    (hv : ∀ x a, Paired θ g (J x a v) (J (site g.1 x) (β g a) v))
    (hu : ∀ x a, Paired θ g (U x a) (U (site g.1 x) (β g a)))
    (hc : ∀ i : ↥X, ∀ j : ↥Y, j.val = site g.1 i.val → c' j = β g (c i))

include e hu hc in
theorem background_turn (p : Fin l ≃ ↥X) (q : Fin l' ≃ ↥Y) :
    Paired θ g (background S U p c) (background S U q c') := by
  let σ := (p.trans (siteEquiv g e)).trans q.symm
  have hh (i : Fin l) : (q (σ i)).val = site g.1 (p i).val := by
    rw [show σ i = q.symm (siteEquiv g e (p i)) from rfl,q.apply_symm_apply]
    rfl
  have hm : Matches g σ (Start.layout F S.pos le_rfl p) (Start.layout F S.pos le_rfl q) := by
    refine ⟨fun _ => rfl,fun i => ?_⟩
    change r • embed (q (σ i)).val = point_linear g.1 (r • embed (p i).val)
    rw [hh,embed_site,map_smul,point_linear_apply]
  exact hm.product S.protect S.small (fun i => U (p i).val (c (p i)))
    (fun j => U (q j).val (c' (q j))) (fun i => by
      rw [hc _ _ (hh i),hh]
      exact hu _ _)

include e hv hc in
theorem choice_turn (h : X.card = l) (h' : Y.card = l) :
    Paired θ g ((choice S J c).chosen X l h (fun _ => v))
      ((choice S J c').chosen Y l h' (fun _ => v)) := by
  have hp {m : ℕ} (p : Fin m ≃ ↥X) (q : Fin m ≃ ↥Y) :
      Paired θ g ((choice S J c).product p (fun _ => v))
        ((choice S J c').product q (fun _ => v)) := by
    rw [choice_product_eq,choice_product_eq]
    exact background_turn S (fun x a => J x a v) e hv hc p q
  cases l with
  | zero => exact hp _ _
  | succ l =>
    cases l with
    | zero =>
      obtain ⟨x,rfl⟩ := card_eq_one.mp h
      have he : Y = {site g.1 x} := e.symm.trans (image_singleton ..)
      clear e
      subst Y
      rw [choice_singleton,choice_singleton,hc ⟨x,mem_singleton_self _⟩ ⟨_,mem_singleton_self _⟩ rfl]
      exact (hv x _).move x
    | succ => exact hp _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked
end
