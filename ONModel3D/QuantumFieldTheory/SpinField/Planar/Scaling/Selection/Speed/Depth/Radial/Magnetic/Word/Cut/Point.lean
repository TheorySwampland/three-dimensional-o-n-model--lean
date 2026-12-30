module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Row

/-! A fixed set of point templates gives the same signed programs at
all physical meshes. An atom records the original leg or the position
and color relative to one marked sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut

open Critical Network Diagram Eliminate
open QFTInfra.Foundation (Point)
open Stress.Insertion.Radial (Word)
open Finset
open scoped Classical

variable {s : Shape} {κ : Type} [Fintype κ] {a b u v : ℝ}
    (Δ : ℝ) (c : κ → Label a b →₀ ℝ) (d : κ → Label u v →₀ ℝ)

abbrev Atom (s : Shape) := Leg s ⊕ (Chain s × ℕ × Point 2 × Fin 2)

abbrev Key (s : Shape) (κ : Type) := Chain s × ℕ × κ × κ

def points (i : Chain s) (j : ℕ) (w : Word) (x : Fin w.length → Point 2) :
    Multiset (Atom s) :=
  (univ : Finset (Fin w.length)).val.map fun k => .inr (i,j,x k,w.label k)

theorem points_card (i : Chain s) (j : ℕ) (w : Word) (x : Fin w.length → Point 2) :
    (points i j w x).card = w.length := by
  rw [points,Multiset.card_map]
  exact card_univ.trans (Fintype.card_fin _)

def scheme (s : Shape) : Scheme s (Atom s) (Key s κ) κ where
  leg := Sum.inl
  wall i j := {
    inside := fun k => Program.combine (fun w : (c k).support => c k w.val)
      (fun w => Program.word (points i j w.val.val w.val.val.point))
    outside := fun k => Program.combine
      (fun w : (d k).support => d k w.val * (w.val.val.scale Δ)⁻¹)
      (fun w => Program.word (points i j w.val.val w.val.val.outer))
    key := fun k l => (i,j,k,l) }

/-- Uniformity includes all allowed positions of the templates,
different graph shapes, and the empty family of basis indices. -/
theorem scheme_bound :
    ∃ (L : ℕ) (H : ℝ), ∀ s : Shape, (scheme Δ c d s).Bounded L H := by
  let m (k : κ) := univ.sup fun w : (c k).support => w.val.val.length
  let n (k : κ) := univ.sup fun w : (d k).support => w.val.val.length
  let g (k : κ) := ∑ w : (c k).support, |c k w.val|
  let h (k : κ) := ∑ w : (d k).support, |d k w.val * (w.val.val.scale Δ)⁻¹|
  obtain ⟨L,hL⟩ := (Set.finite_range (fun k => max (m k) (n k))).bddAbove
  obtain ⟨H,hH⟩ := (Set.finite_range (fun k => max (g k) (h k))).bddAbove
  have hn (k : κ) : max (m k) (n k) ≤ L := hL (Set.mem_range_self _)
  have hb (k : κ) : max (g k) (h k) ≤ H := hH (Set.mem_range_self _)
  refine ⟨L,H,fun t i j _ => ⟨fun k => ?_,fun k => ?_⟩⟩
  · let U := fun w : (c k).support =>
      Program.word (β := Key t κ) (points i j w.val.val w.val.val.point)
    have hu (w : (c k).support) : (U w).Budget L 1 := by
      refine (Program.Budget.word _).mono ?_ le_rfl
      rw [points_card]
      exact (show w.val.val.length ≤ m k from le_sup
        (f := fun y : (c k).support => y.val.val.length) (mem_univ w)).trans
        ((le_max_left _ _).trans (hn k))
    exact (Program.Budget.combine hu (fun w => c k w.val)).mono le_rfl
      ((mul_one _).trans_le ((le_max_left _ _).trans (hb k)))
  · let U := fun w : (d k).support =>
      Program.word (β := Key t κ) (points i j w.val.val w.val.val.outer)
    have hu (w : (d k).support) : (U w).Budget L 1 := by
      refine (Program.Budget.word _).mono ?_ le_rfl
      rw [points_card]
      exact (show w.val.val.length ≤ n k from le_sup
        (f := fun y : (d k).support => y.val.val.length) (mem_univ w)).trans
        ((le_max_right _ _).trans (hn k))
    exact (Program.Budget.combine hu (fun w => d k w.val * (w.val.val.scale Δ)⁻¹)).mono le_rfl
      ((mul_one _).trans_le ((le_max_right _ _).trans (hb k)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut
end
