module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Affine.Packet

/-! The transport relation is multiplicative. Induction from the leaves commutes with the relabeling of all parent and child sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Affine

open Finset
open Network.Flow (Item Family Sphere Within Legal Fit Frame)
open Network.Flow.Mark (Book Leg Space token affine Similar placeLeg)
open Network.Flow.Mark.Tree (children mem_children product branch_induction Old nodes)
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {J : Type} [CommRing J] [Algebra ℝ J] {g : Sphere} {y : Point 2}
  {z z' w w' : Branch (Space J) Sphere}

variable {A B : ℝ} {s : Finset Item} {p : Option Item}

theorem tracks_prod {u v : Item → Branch (Space J) Sphere}
    (h : ∀ i ∈ s, Tracks g (u i) (v i)) :
    Tracks g (∏ i ∈ s, u i) (∏ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty]
    exact Tracks.one _
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem tracks_product {u v : Item → Branch (Space J) Sphere}
    {f : Item → Item} (hr : Refine.Relabel A B s f) (hp : Old s p)
    (h : ∀ i ∈ children A B s p, Tracks g (u (f i)) (v i)) :
    Tracks g (product A B (s.image f) u (p.map f)) (product A B s v p) := by
  have hi : Set.InjOn f ↑(children A B s p) := fun _ hx _ hy =>
    hr.inj (mem_children.mp hx).1 (mem_children.mp hy).1
  rw [product,hr.children hp,prod_image hi]
  exact tracks_prod h

theorem tracks_forest {f : Item → Item} (ha : 1 ≤ A) (hb : 1 ≤ B) (hr : Refine.Relabel A B s f)
    (R' R : Item → Branch (Space J) Sphere → Branch (Space J) Sphere)
    (h : ∀ i x' x, Tracks g x' x → Tracks g (R' (f i) x') (R i x)) :
    Tracks g (forest R' A B (s.image f)) (forest R A B s) := by
  let u := states R' A B (s.image f)
  let v := states R A B s
  have hv : ∀ i ∈ s, Tracks g (u (f i)) (v i) := by
    refine branch_induction ha hb fun i hi ih => ?_
    have ho : Old s (some i) := fun j he => (Option.some.inj he) ▸ hi
    have h₁ : u (f i) = R' (f i) (product A B (s.image f) u (some (f i))) :=
      solves R' ha hb _ (mem_image_of_mem f hi)
    have h₂ : v i = R i (product A B s v (some i)) := solves R ha hb _ hi
    rw [h₁,h₂]
    exact h i _ _ (tracks_product (u := u) (v := v) hr ho ih)
  exact tracks_product (u := u) (v := v) hr (p := none) (fun _ he => nomatch he)
    (fun i hi => hv i (mem_children.mp hi).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Affine
end
