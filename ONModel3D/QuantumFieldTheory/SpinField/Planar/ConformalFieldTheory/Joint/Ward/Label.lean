module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Ward.Definition

/-! # Coordinates of the polarized labels

A label of a fixed species is a vector in a coordinate space. The joint
family is multilinear in these coordinates at separated positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

variable {G : Mixed} {n : ℕ} {l : Fin n → Label} {x : Config 2 n}

/-- Linearity in every polarization, with a smooth dependence on separated positions. -/
structure IsPolarized (G : Mixed) : Prop where
  smooth : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x}
  spin : ∀ n l (x : Config 2 n), Function.Injective x → ∀ i : Fin n,
    IsLinearMap ℝ (fun v : Current.SpinVector => G n (Function.update l i (.inl (.inl v))) x)
  current : ∀ n l (x : Config 2 n), Function.Injective x → ∀ i : Fin n,
    IsLinearMap ℝ (fun v : Point 2 => G n (Function.update l i (axial v)) x)
  tensor : ∀ n l (x : Config 2 n), Function.Injective x → ∀ i : Fin n,
    IsLinearMap ℝ (fun A : Frame 2 => G n (Function.update l i (.inr A)) x)

theorem IsSplit.polarized {Δ Bj Bt : ℝ} {P : Current.Mixed}
    {Q : ScalarStressKernel 2 (Fin 2)} (hs : IsSplit Δ Bj Bt P Q G) : IsPolarized G :=
  ⟨hs.smooth, hs.spinLinear, hs.currentLinear, hs.tensorLinear⟩

namespace Slot

/-- Coordinates of the three species together. -/
abbrev Index : Type := Fin 2 ⊕ Fin 3 ⊕ (Fin 3 × Fin 3)

/-- The label with the given coordinates and the species of a reference label. -/
def assemble : Label → (Index → ℝ) → Label
  | .inl (.inl _), w => .inl (.inl fun a => w (.inl a))
  | .inl (.inr _), w => .inl (.inr ((), fun a => w (.inr (.inl a))))
  | .inr _, w => .inr (Matrix.of fun a b => w (.inr (.inr (a,b))))

/-- Coordinates of a label, equal to zero for the other two species. -/
def coordinate : Label → Index → ℝ
  | .inl (.inl s) => Sum.elim s (fun _ => 0)
  | .inl (.inr v) => Sum.elim (fun _ => 0) (Sum.elim v.2 fun _ => 0)
  | .inr A => Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun p => A p.1 p.2)

theorem assemble_coordinate (m : Label) : assemble m (coordinate m) = m := by
  rcases m with (s | v) | A <;> rfl

theorem assemble_transform (Q : Frame 2) (m : Label) :
    assemble (CurrentStressKernel.transform Q m) = assemble m := by
  rcases m with (s | v) | A <;> rfl

theorem assemble_rotate (Q : Frame 2) (m : Label) :
    assemble (CurrentStressKernel.rotate Q m) = assemble m := by
  rcases m with (s | v) | A <;> rfl

/-- One slot of a word as a linear function of the coordinates. -/
theorem linear (hG : IsPolarized G) (l : Fin n → Label) (hx : Function.Injective x)
    (i : Fin n) (m : Label) :
    IsLinearMap ℝ (fun w => G n (Function.update l i (assemble m w)) x) := by
  rcases m with (s | v) | A
  · have h := hG.spin n l x hx i
    exact ⟨fun u w => h.map_add (fun a => u (.inl a)) (fun a => w (.inl a)),
      fun r w => h.map_smul r (fun a => w (.inl a))⟩
  · have h := hG.current n l x hx i
    exact ⟨fun u w => h.map_add (fun a => u (.inr (.inl a))) (fun a => w (.inr (.inl a))),
      fun r w => h.map_smul r (fun a => w (.inr (.inl a)))⟩
  · have h := hG.tensor n l x hx i
    exact ⟨fun u w => h.map_add (Matrix.of fun a b => u (.inr (.inr (a,b))))
        (Matrix.of fun a b => w (.inr (.inr (a,b)))),
      fun r w => h.map_smul r (Matrix.of fun a b => w (.inr (.inr (a,b))))⟩

private theorem assemble_update (l : Fin n → Label) (w : Fin n → Index → ℝ) (i : Fin n)
    (v : Index → ℝ) :
    (fun j => assemble (l j) (Function.update w i v j)) =
      Function.update (fun j => assemble (l j) (w j)) i (assemble (l i) v) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

/-- A word as a multilinear function of the coordinates of all labels. -/
def form (hG : IsPolarized G) (l : Fin n → Label) (hx : Function.Injective x) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => Index → ℝ) ℝ where
  toFun w := G n (fun i => assemble (l i) (w i)) x
  map_update_add' := by
    intro d w i u v
    cases Subsingleton.elim d (instDecidableEqFin n)
    simp only [assemble_update]
    exact (linear hG (fun j => assemble (l j) (w j)) hx i (l i)).map_add u v
  map_update_smul' := by
    intro d w i r v
    cases Subsingleton.elim d (instDecidableEqFin n)
    simp only [assemble_update]
    exact (linear hG (fun j => assemble (l j) (w j)) hx i (l i)).map_smul r v

/-- Labels of a basis word with the species of l. -/
def unit (l : Fin n → Label) (κ : Fin n → Index) (i : Fin n) : Label :=
  assemble (l i) (Pi.single (κ i) 1)

/-- Expansion of all slots at once. -/
theorem expand (hG : IsPolarized G) (l : Fin n → Label) (hx : Function.Injective x)
    (w : Fin n → Index → ℝ) :
    G n (fun i => assemble (l i) (w i)) x =
      ∑ κ : Fin n → Index, (∏ i, w i (κ i)) * G n (unit l κ) x := by
  have hw : w = fun i => ∑ k, w i k • (Pi.single k 1 : Index → ℝ) := by
    funext i
    exact pi_eq_sum_univ' (w i)
  change form hG l hx w = _
  conv_lhs => rw [hw]
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

end Slot
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
