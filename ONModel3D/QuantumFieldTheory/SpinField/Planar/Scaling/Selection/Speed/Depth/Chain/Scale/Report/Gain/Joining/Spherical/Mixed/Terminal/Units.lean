module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Modify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Build

/-! A leg normalization contributes a scalar and passes through the
marked recursion. Products compare with the product of those scalars. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
open Diagram (Branch Shape Data)
open Diagram.Forest (children subtree)
variable {κ J : Type} [CommRing J] {F : Frame κ} {v w : Family}
    {s : Shape} {X Y : Data s} {i j : Branch s} {p : Option (Branch s)}
    {t : Leg → Spacing}


variable {L : Space J →ₗ[J] J}
    {x y : Space J} {m : Leg → J}

def factor (m : Leg → J) : Item → J := Sum.elim m (fun _ => 1)

def Changes (L : Space J →ₗ[J] J) (t : Leg → Spacing) (m : Leg → J) : Prop :=
  ∀ x, Same L (token J x) (m x • token J (replace t x))

theorem Same.product {ι : Type} {a : Finset ι} {f g : ι → Space J} {c : ι → J}
    (h : ∀ i ∈ a, Same L (f i) (c i • g i)) :
    Same L (∏ i ∈ a, f i) ((∏ i ∈ a, c i) • ∏ i ∈ a, g i) := by
  induction a using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty,prod_empty,one_smul]
    exact .refl _ _
  | @insert i a ha ih =>
    rw [prod_insert ha,prod_insert ha,prod_insert ha]
    have he := (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
    rw [smul_mul_assoc,mul_smul_comm,← mul_smul] at he
    exact he

variable [Algebra ℝ J] [Fintype κ] (b : Book κ) (D : Module.End J (κ → J))

theorem Changes.rule (B : Spacing) (hm : Changes L t m) (u : Item)
    {c : J} (hh : Same L x (c • y)) :
    Same L (b.rule L D B (token J) u x)
      ((factor m u * c) • b.rule L D B (token J) (edit t u) y) := by
  rcases u with l|⟨z,r,n⟩
  · have he := (hm l).mul hh
    rw [smul_mul_assoc,mul_smul_comm,← mul_smul] at he
    exact he
  change Same L (b.packet L D B (z,r) x (n+1)) ((1*c) • b.packet L D B (z,r) y (n+1))
  rw [one_mul,← packet_apply b L D B (z,r) y,← map_smul,packet_apply]
  exact hh.packet b D _ _ _

omit [Algebra ℝ J] [Fintype κ] in
theorem evaluate_items {A B : ℝ} {R : Item → Space J → Space J}
    (hi : Function.Injective (Tree.item X))
    (he : Tree.Evaluates A B R (Tree.items X) x) :
    ∃ f : Branch s → Space J, x = Tree.merge A B X f none ∧
      ∀ i, f i = R (Tree.item X i) (Tree.merge A B X f (some i)) := by
  obtain ⟨v,hv,rfl⟩ := he
  have hx := Tree.item_product (A := A) (B := B) hi
    (w := v) (v := v ∘ Tree.item X) (fun _ => rfl)
  refine ⟨v ∘ Tree.item X,hx none,fun i => ?_⟩
  exact (hv _ (Tree.mem_items.mpr ⟨i,rfl⟩)).trans (congrArg _ (hx (some i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! Finite retuning under a legal diagram. Each input label
contributes exactly once, including those enclosed by several chains. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
open Diagram (Branch Shape Data)
open Diagram.Forest (children subtree)
variable {κ J : Type} [CommRing J] {F : Frame κ} {v w : Family}
    {s : Shape} {X Y : Data s} {i j : Branch s} {p : Option (Branch s)}
    {t : Leg → Spacing}


open Diagram.Forest
variable [Algebra ℝ J] [Fintype κ] (b : Book κ) (D : Module.End J (κ → J))
  {L : Space J →ₗ[J] J} {m : Leg → J}

def weight (F : Frame κ) (m : Leg → J) (X : Data s) (i : Branch s) :=
  ∏ j ∈ subtree F.protect F.ratio.val X univ i, factor m (Tree.item X j)

local notation "rule₀" => b.rule L D F.ratio (token J)
local notation "A" => F.protect
local notation "B" => F.ratio.val

set_option maxHeartbeats 750000 in
theorem Changes.compare (h : Fit F) (hm : Changes L t m)
    (hv : Diagram.Valid A B X)
    {f g : Branch s → Space J}
    (hf : ∀ i, f i = rule₀ (Tree.item X i) (Tree.merge A B X f (some i)))
    (hg : ∀ i, g i = rule₀ (edit t (Tree.item X i)) (Tree.merge A B X g (some i)))
    (i : Branch s) :
    Same L (f i) (weight F m X i • g i) := by
  have ha := one_lt_two.trans_le (Book.bound h)
  generalize he : (subtree A B X univ i).card = n
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    have hw : weight F m X i = factor m (Tree.item X i) *
        ∏ j ∈ children A B X univ (some i), weight F m X j := by
      unfold weight
      rw [← prod_biUnion (child_subtrees_disjoint hv ha h.ratio _),
        children_biUnion ha h.ratio (mem_univ _)]
      exact (mul_prod_erase _ _ (mem_subtree.mpr ⟨mem_univ _,Or.inl rfl⟩)).symm
    rw [hf i,hg i,hw]
    apply hm.rule b D
    exact Same.product fun j hj => ih _ ((child_subtree_card_lt ha h.ratio hj).trans_eq he) j rfl

set_option maxHeartbeats 1050000 in
theorem Changes.state (h : Fit F) (ht : Smaller t) (hm : Changes L t m)
    (hv : Legal A B v.2) :
    Same L (b.state L D F v) ((∏ i, factor m (v.2 i)) • b.state L D F (chart t v)) := by
  have ha := one_lt_two.trans_le (Book.bound h)
  have hd : Diagram.Valid A B (Tree.data v) :=
    valid_draw h.one F.ratio_ge h.ratio (P := kinds v) (fun _ => rfl) hv
  have e₁ := b.evaluates L D h hv
  have e₂ := b.evaluates L D h (w := chart t v) (ht.legal h.one hv)
  rw [← Tree.items_draw] at e₁
  rw [← edit_nodes] at e₂
  obtain ⟨f,hf,hf'⟩ := evaluate_items (Tree.item_injective h.one F.ratio_ge hv) e₁
  obtain ⟨g,hg,hg'⟩ := evaluate_items (ht.inject h.one F.ratio_ge hv) e₂
  simp only [Tree.merge,ht.children_eq h.one F.ratio_ge hv,edit_item] at hg hg'
  have hw : ∏ i ∈ children A B (Tree.data v) univ none, weight F m (Tree.data v) i =
      ∏ i, factor m (v.2 i) := by
    unfold weight
    rw [← prod_biUnion (child_subtrees_disjoint hd ha h.ratio none)]
    rw [show (children A B (Tree.data v) univ none).biUnion
      (subtree A B (Tree.data v) univ) = univ from roots_biUnion ha h.ratio _]
    have hb : Function.Bijective (fun i : Branch (form (kinds v)) =>
        owner (kinds v) (Diagram.first i)) := by
      refine ⟨?_,Tree.owner_first _⟩
      intro i j hij
      apply Tree.item_injective h.one F.ratio_ge hv
      rw [Tree.item_draw,Tree.item_draw]
      exact congrArg _ hij
    exact Fintype.prod_equiv (Equiv.ofBijective _ hb) _ _ fun i =>
      congrArg (factor m) (Tree.item_draw v i)
  rw [hf,hg,← hw]
  exact Same.product fun i _ => hm.compare b D h hd hf' hg' i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end
