module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Connected

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked.Column

/-! The marked subset and its complement move under one bijection, so both parts retain the original assignment. -/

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

include e hv hu hc

theorem assigned_turn (f : X'.image (site g.1) = Y')
    (hx : X' ⊆ X) (hy : Y' ⊆ Y) (h : X'.card = l) (h' : Y'.card = l) :
    Paired θ g (assigned S J U hx h c (fun _ => v))
      (assigned S J U hy h' c' (fun _ => v)) := by
  have hdiff : (X \ X').image (site g.1) = Y \ Y' := by
    rw [Finset.image_sdiff _ _ (site g.1).injective,e,f]
  let d := splitEquiv A hx c
  let d' := splitEquiv A hy c'
  have hs : ∀ i : ↥X', ∀ j : ↥Y', j.val = site g.1 i.val → d'.1 j = β g (d.1 i) :=
    fun i j hij => hc ⟨i.val,hx i.property⟩ ⟨j.val,hy j.property⟩ hij
  have hb : ∀ i : ↥(X \ X'), ∀ j : ↥(Y \ Y'), j.val = site g.1 i.val → d'.2 j = β g (d.2 i) :=
    fun i j hij => hc ⟨i.val,(mem_sdiff.mp i.property).1⟩ ⟨j.val,(mem_sdiff.mp j.property).1⟩ hij
  exact combine S.pos S.lower hx hy (choice_turn S J v f hv hs h h')
    (background_turn S U hdiff hu hb (rest _) (rest _))

theorem polynomial_turn (l : ℕ) :
    Related θ g (polynomial S J U c l (fun _ => v)) (polynomial S J U c' l (fun _ => v)) := by
  rw [polynomial,polynomial,_root_.sum_apply,_root_.sum_apply]
  conv_rhs => rw [← Equiv.sum_comp (Turn.Seed.subsets e l)]
  refine related_sum fun i _ => ?_
  have hx := mem_powersetCard.mp i.property
  have hy := mem_powersetCard.mp ((Turn.Seed.subsets e l) i).property
  have h := assigned_turn S J U v e hv hu hc rfl hx.1 hy.1 hx.2 hy.2
  change Related θ g (Precision.Seed.stamp F u r X i.val (assigned S J U hx.1 hx.2 c (fun _ => v)))
    (Precision.Seed.stamp F u r Y ((Turn.Seed.subsets e l) i).val
      (assigned S J U hy.1 hy.2 c' (fun _ => v)))
  intro f q hf
  rw [Precision.Seed.stamp,Precision.Seed.stamp,N.eval_reindex,N.eval_reindex]
  refine Turn.Seed.paired_iff.mp h _ _ fun a b hab => ?_
  rw [N.pre_apply,N.pre_apply]
  exact hf (i.val,a) (((Turn.Seed.subsets e l) i).val,b) ⟨rfl,hab⟩

theorem initial_turn (l j : ℕ) :
    Related θ g (Precision.Seed.initial S J U c l j (fun _ => v)) (Precision.Seed.initial S J U c' l j (fun _ => v)) := by
  by_cases h : j = 0
  · simp only [Precision.Seed.initial,ite_eq_left h]
    exact polynomial_turn S J U v e hv hu hc l
  simp only [Precision.Seed.initial,ite_eq_right h,_root_.zero_apply]
  exact related_zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked
end
