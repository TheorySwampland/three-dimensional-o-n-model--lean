module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume.Diameter
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Lattice
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram

open QFTInfra.Foundation Critical

/-- A shape keeps the order of the magnetic legs and the decomposition of
the marked spheres into nonempty chains. The last entry is the number of
additional spheres on each chain after its first one. -/
abbrev Shape := ℕ × Σ n : ℕ, Fin n → ℕ

abbrev Leg (s : Shape) := Fin s.1
abbrev Chain (s : Shape) := Fin s.2.1
abbrev Mark (s : Shape) := Σ i : Chain s, Fin (s.2.2 i + 1)
abbrev Node (s : Shape) := Leg s ⊕ Mark s

abbrev Data (s : Shape) :=
  (Leg s → Point 2 × Spacing × Fin 2) × (Chain s → Point 2 × Spacing)

def marks (s : Shape) : ℕ := ∑ i, (s.2.2 i + 1)

def endpoints (s : Shape) : ℕ := s.1 + s.2.1

theorem card_mark (s : Shape) : Fintype.card (Mark s) = marks s := by
  simp only [Mark,Fintype.card_sigma,Fintype.card_fin,marks]

variable {s : Shape}

def center (x : Data s) : Node s → Point 2
  | .inl i => (x.1 i).1
  | .inr w => (x.2 w.1).1

def size (B : ℝ) (x : Data s) : Node s → ℝ
  | .inl i => (x.1 i).2.1.val
  | .inr w => (x.2 w.1).2.val * B^w.2.val

theorem positive {B : ℝ} (hB : 0 < B) (x : Data s) (i : Node s) :
    0 < size B x i := by
  cases i with
  | inl i => exact (x.1 i).2.1.property
  | inr w => exact mul_pos (x.2 w.1).2.property (pow_pos hB _)

def lower (A B : ℝ) (x : Data s) : Node s → ℝ
  | .inl _ => 0
  | .inr w => size B x (.inr w) / A

def upper (A B : ℝ) (x : Data s) (i : Node s) : ℝ := A * size B x i

def region (A B : ℝ) (x : Data s) (i : Node s) : Set (Point 2) :=
  {y | lower A B x i ≤ radius (y - center x i) ∧ radius (y - center x i) ≤ upper A B x i}

/-- Open gap between two successive closed annuli. -/
def gap (A B : ℝ) (x : Data s) (i : Chain s) (j : Fin (s.2.2 i)) : Set (Point 2) :=
  {y | upper A B x (.inr ⟨i,j.castSucc⟩) < radius (y - (x.2 i).1) ∧
    radius (y - (x.2 i).1) < lower A B x (.inr ⟨i,j.succ⟩)}

structure Valid (A B : ℝ) (x : Data s) : Prop where
  disjoint : Pairwise (fun i j => Disjoint (region A B x i) (region A B x j))
  empty : ∀ i j k, Disjoint (gap A B x i j) (region A B x k)

abbrev Drawing (A B : ℝ) (s : Shape) := {x : Data s // Valid A B x}

abbrev Graph (A B : ℝ) := Σ s : Shape, Drawing A B s

def diameter (B : ℝ) (x : Data s) : ℝ := Volume.diameter (center x) (size B x)

def budget (B : ℝ) (x : Data s) : ℝ :=
  1 + (endpoints s : ℝ) + (marks s : ℝ) + Volume.omega (center x) (size B x) (diameter B x)

theorem measurable_center : Measurable (center (s := s)) := by
  refine Measurable.of_eval fun i => ?_
  cases i <;> simp only [center] <;> fun_prop

theorem measurable_size (B : ℝ) : Measurable (size B (s := s)) := by
  refine Measurable.of_eval fun i => ?_
  cases i <;> simp only [size] <;> fun_prop

theorem measurable_budget (B : ℝ) : Measurable (budget B (s := s)) :=
  measurable_const.add (Volume.measurable measurable_center (measurable_size B)
    (Volume.measurable_diameter measurable_center (measurable_size B)))

theorem budget_ge (B : ℝ) (x : Data s) :
    1 + (endpoints s : ℝ) + (marks s : ℝ) ≤ budget B x :=
  le_add_of_nonneg_right (Volume.nonneg _ _ _)

theorem size_lower {B M : ℝ} (hB : 0 < B) (x : Data s) (hd : diameter B x = 1)
    (h : budget B x ≤ M) (i : Node s) :
    Real.exp (-M / Volume.unitVolume) ≤ size B x i :=
  Volume.scale_lower_of_budget (center x) (size B x) (positive hB x) hd
    (show _ ≤ budget B x from le_add_of_nonneg_left (by positivity)) h i

variable {A B : ℝ}

def cost (x : Graph A B) : ℝ := budget B x.2.val

theorem cost_nonneg (x : Graph A B) : 0 ≤ cost x :=
  le_trans (by positivity) (budget_ge B x.2.val)

theorem measurable_graph {E : Type*} [MeasurableSpace E] {f : Graph A B → E}
    (h : ∀ s, Measurable (fun x : Drawing A B s => f ⟨s,x⟩)) : Measurable f :=
  fun _ he => MeasurableSpace.measurableSet_iInf.mpr fun s => h s he

theorem measurable_cost : Measurable (cost (A := A) (B := B)) :=
  measurable_graph fun _ => (measurable_budget B).comp measurable_subtypeVal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram
end
