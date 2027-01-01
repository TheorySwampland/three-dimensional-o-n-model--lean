module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Refine.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Refine.Forest

/-! Refining the units of the touched magnetic legs acts on the physical root reading by a single power of their character. The statement allows arbitrary coefficient algebras and arbitrary positions of the insertion point. -/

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

variable {κ : Type} [Fintype κ] [Algebra ℝ J] (b : Book κ)
    {V H : Space J →ₗ[J] J} (D : Module.End J (κ → J)) (D₁ : Matrix κ κ J)
    (hV : ∀ x, V (α x) = V x) (hH : ∀ x, H (α x) = H x)

open Network.Flow (Touches touching each Frame Fit)
open Network.Flow.Room (sift_card of_fit yield_chain)

def selected (A : ℝ) (g : Sphere) (i : Item) : ℕ := if (g,i) ∈ Touches A then 1 else 0

theorem touched (hr : Ratio A B) (hw : Legal A B w.2) (g : Sphere) :
    ∑ i ∈ nodes w, selected A g i = touching A (w,g) := by
  rw [nodes,sum_image (Network.Flow.Mark.Tree.injective hr.one hr.large.le hw).injOn,Network.Flow.touching,sift_card]
  rfl

theorem nodes_yield (A : ℝ) (d : Spacing) (g : Sphere) (w : Family) :
    nodes (each (Network.Flow.yield A d) g w) = (nodes w).image (Network.Flow.yield A d g) := by
  rw [nodes,nodes,image_image]
  rfl

variable {d : Spacing}
    (hχ : ∀ (x : Point 2) (a : Spacing) (j : Fin 2),
      α (token J (x,d*a,j)) = c • α (token J (x,a,j)))

include hV hH hχ

theorem rule_scale (y : Point 2) (B : Spacing) (g : Sphere) (A : ℝ)
    (i : Item) (m : ℕ) (x x' : Branch (Space J) Sphere)
    (h : Scaled α (c^m) x x') :
    let R := rule (physical b V H D D₁) (token J) B y
    Scaled α (c ^ (selected A g i + m)) (R (Network.Flow.yield A d g i) x) (R i x') := by
  rcases i with ⟨p,a,j⟩|⟨p,a,n⟩
  · rw [pow_add]
    have hu : Factor α (c ^ selected A g (.inl (p,a,j)))
        (token J ((Network.Flow.yield A d g (.inl (p,a,j))).pin)) (token J (p,a,j)) := by
      by_cases hi : (g,Sum.inl (p,a,j)) ∈ Touches A
      · rw [Network.Flow.yield,selected,ite_eq_left hi,ite_eq_left hi,pow_one]
        exact hχ p a j
      rw [Network.Flow.yield,selected,ite_eq_right hi,ite_eq_right hi,pow_zero,Factor,one_smul]
      rfl
    have he : ∃ l, Network.Flow.yield A d g (.inl (p,a,j)) = .inl l := by
      rw [Network.Flow.yield]
      split <;> exact ⟨_,rfl⟩
    obtain ⟨l,hl⟩ := he
    rw [hl] at hu ⊢
    exact (Scaled.leaf hu).mul h
  have ht : (g,Sum.inr (p,a,n)) ∉ Touches A := fun ht => Nat.succ_ne_zero n ht.1
  rw [yield_chain (show 0 < Item.marks (.inr (p,a,n)) from Nat.succ_pos n),
    selected,ite_eq_right ht,zero_add]
  exact packet_scale b D D₁ hV hH y B (p,a) h (n+1)

theorem root {F : Frame κ} (y : Point 2) (hf : Fit F)
    (hw : Legal F.protect F.ratio.val w.2) (hd : d.val ≤ 1) (g : Sphere) :
    (Template.read V H).root
      (sample b V H D D₁ y F (each (Network.Flow.yield F.protect d) g w)) =
    c ^ touching F.protect (w,g) * (Template.read V H).root (sample b V H D D₁ y F w) := by
  let R := rule (physical b V H D D₁) (token J) F.ratio y
  have hs := scaled_forest (legal_set (of_fit hf) hw) (relabel (of_fit hf) hw hd g)
    R (selected F.protect g) (fun i _ => rule_scale b D D₁ hV hH hχ y F.ratio g F.protect i)
  rw [touched (of_fit hf) hw,← nodes_yield] at hs
  exact hs.root hV hH

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Refine
end
