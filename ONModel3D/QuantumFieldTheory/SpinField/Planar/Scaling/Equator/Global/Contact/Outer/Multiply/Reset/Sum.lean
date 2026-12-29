module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Restore

/-! Finite sums over pairs of label fibers and the corresponding weighted marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset

open Finset Matrix Redraw

theorem sum_label_factors {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (a : X → I) (b : Y → J)
    (L : X → I → ℝ) (R : Y → J → ℝ) (C : I → J → ℝ)
    (hL : ∀ x i, a x ≠ i → L x i = 0) (hR : ∀ y j, b y ≠ j → R y j = 0) :
    (∑ x, ∑ y, L x (a x) * R y (b y) * C (a x) (b y)) =
      ∑ i, ∑ j, (∑ x, L x i) * (∑ y, R y j) * C i j := by
  let g (w : X × Y) := L w.1 (a w.1) * R w.2 (b w.2) * C (a w.1) (b w.2)
  have hg : (∑ x, ∑ y, g (x,y)) = ∑ w, g w := (Fintype.sum_prod_type g).symm
  change (∑ x, ∑ y, g (x,y)) = _
  rw [hg,← sum_fiberwise univ (Prod.map a b) g,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hf : fiber (Prod.map a b) (i,j) = (fiber a i) ×ˢ (fiber b j) := by
    ext w
    simp only [mem_fiber,Finset.mem_product,Prod.ext_iff]
    rfl
  change (∑ w ∈ fiber (Prod.map a b) (i,j), g w) = _
  rw [hf,sum_product]
  have hls : (∑ x ∈ fiber a i, L x i) = ∑ x, L x i :=
    sum_subset (subset_univ _) fun x _ hx => hL x i fun h => hx (mem_fiber.mpr h)
  have hrs : (∑ y ∈ fiber b j, R y j) = ∑ y, R y j :=
    sum_subset (subset_univ _) fun y _ hy => hR y j fun h => hy (mem_fiber.mpr h)
  rw [← hls,← hrs]
  simp only [sum_mul,mul_sum]
  rw [sum_comm (s := fiber b j) (t := fiber a i)]
  exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => by
    simp only [g,mem_fiber.mp hx,mem_fiber.mp hy]

theorem sum_tagged_mass {A K : Type} [Fintype A] [Fintype K] [DecidableEq K]
    (a : A → K) (w : A → ℝ) (f : K → ℝ) :
    (∑ k, mass a w k * f k) = ∑ x, w x * f (a x) := by
  rw [← sum_fiberwise univ a (fun x => w x * f (a x))]
  refine sum_congr rfl fun k _ => ?_
  rw [mass,sum_mul]
  exact sum_congr rfl fun x hx => by rw [mem_fiber.mp hx]

theorem sum_split_pair {X Y U V : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    (f : (X × U) × (Y × V) → ℝ) :
    (∑ w, f w) = ∑ u, ∑ v, ∑ x, ∑ y, f ((x,u),(y,v)) := by
  let e := (Equiv.prodProdProdComm U X V Y).symm.trans
    ((Equiv.prodComm U X).prodCongr (Equiv.prodComm V Y))
  rw [← e.sum_comp f]
  simp only [Fintype.sum_prod_type]
  rfl

theorem sum_left_weight {A B Z : Type} [Fintype A] [Fintype B] [Fintype Z]
    (p : Matrix (A × B) Z ℝ) (f : A → ℝ) :
    (∑ z, ∑ w, p w z * f w.1) = ∑ x, Label.left p x * f x := by
  simp only [Label.left,Fintype.sum_prod_type,Finset.sum_mul]
  exact sum_comm

theorem sum_right_weight {A B Z : Type} [Fintype A] [Fintype B] [Fintype Z]
    (p : Matrix (A × B) Z ℝ) (f : B → ℝ) :
    (∑ z, ∑ w, p w z * f w.2) = ∑ y, Label.right p y * f y := by
  simp only [Label.right,Fintype.sum_prod_type_right,Finset.sum_mul]
  exact sum_comm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset
end
