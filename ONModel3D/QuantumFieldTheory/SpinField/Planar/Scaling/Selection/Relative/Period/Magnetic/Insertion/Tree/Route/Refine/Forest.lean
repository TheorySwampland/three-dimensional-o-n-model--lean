module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Refine.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Refine.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Refine.Scale

/-! A compatible change at each node multiplies the parent product by the product of its factors. The final exponent is the sum of the individual changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Refine

open Finset
open Network.Flow (Item Family Sphere Within Legal Free)
open Network.Flow.Mark.Tree (children mem_children child_inside product branch_induction
  position Old nodes mem_nodes parent nested smaller)
open Network.Flow.Room (Ratio)
open Critical (Spacing)
open scoped Classical

variable {A B : ℝ} {s : Finset Item} {i j : Item} {p : Option Item} {w : Family}

open Network.Flow.Mark (Book Leg Space token)
open QFTInfra.Foundation (Point)
variable {J : Type} [CommRing J] {α : Space J →ₐ[J] Space J}
    {c e : J} {x y u v : Space J} {z z' r r' : Branch (Space J) Sphere}

theorem scaled_prod {u v : Item → Branch (Space J) Sphere} (m : Item → ℕ)
    (h : ∀ i ∈ s, Scaled α (c ^ m i) (u i) (v i)) :
    Scaled α (c ^ ∑ i ∈ s, m i) (∏ i ∈ s, u i) (∏ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty,sum_empty,pow_zero]
    exact Scaled.one _
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi,pow_add]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem scaled_product {u v : Item → Branch (Space J) Sphere}
    {f : Item → Item} (hr : Relabel A B s f) (hp : Old s p) (m : Item → ℕ)
    (h : ∀ i ∈ children A B s p, Scaled α (c ^ m i) (u (f i)) (v i)) :
    Scaled α (c ^ ∑ i ∈ children A B s p, m i)
      (product A B (s.image f) u (p.map f)) (product A B s v p) := by
  have hi : Set.InjOn f ↑(children A B s p) := fun _ hx _ hy =>
    hr.inj (mem_children.mp hx).1 (mem_children.mp hy).1
  rw [product,hr.children hp,prod_image hi]
  exact scaled_prod m h

theorem scaled_forest {f : Item → Item} (hs : LegalSet A B s) (hr : Relabel A B s f)
    (R : Item → Branch (Space J) Sphere → Branch (Space J) Sphere) (a : Item → ℕ)
    (h : ∀ i ∈ s, ∀ (m : ℕ) (x x'), Scaled α (c ^ m) x x' →
      Scaled α (c ^ (a i + m)) (R (f i) x) (R i x')) :
    Scaled α (c ^ ∑ i ∈ s, a i) (forest R A B (s.image f)) (forest R A B s) := by
  let u := states R A B (s.image f)
  let v := states R A B s
  let r := amount A B s a
  have hv : ∀ i ∈ s, Scaled α (c ^ r i) (u (f i)) (v i) := by
    refine branch_induction hs.ratio.one hs.ratio.large.le fun i hi ih => ?_
    have ho : Old s (some i) := fun j he => (Option.some.inj he) ▸ hi
    have h₁ : u (f i) = R (f i) (product A B (s.image f) u (some (f i))) :=
      solves R hs.ratio.one hs.ratio.large.le _ (mem_image_of_mem f hi)
    have h₂ : v i = R i (product A B s v (some i)) :=
      solves R hs.ratio.one hs.ratio.large.le _ hi
    rw [h₁,h₂,show r i = _ from amount_eq hs.ratio a hi]
    exact h i hi _ _ _ (scaled_product (u := u) (v := v) hr ho r ih)
  rw [← total_amount hs a]
  exact scaled_product (u := u) (v := v) hr (p := none) (fun _ he => nomatch he) r
    (fun i hi => hv i (mem_children.mp hi).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Refine
end
