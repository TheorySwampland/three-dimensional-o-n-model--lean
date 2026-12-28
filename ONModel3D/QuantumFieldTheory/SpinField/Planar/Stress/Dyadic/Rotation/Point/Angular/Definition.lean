module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip

/-!
# Weighted angular readings at a single lattice scale

Use the lower bound on the planar separation as a free variable.
Taking the supremum over this variable has the same effect as using
the minimum of the projected distances and one.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

open QFTInfra.Foundation
open Real (exp)
open Grid (Law)
open Shear (Gap Good Regular gamma rotate slide)
open Harmonic (row seamCost period BoundedCharts Family coeff)

namespace Angular

/-- A table evaluated at imaginary height b with time axis t. -/
abbrev Signal := (n : ℕ) → Fin 3 → Fin 3 → (Fin n → Fin 2) → Config 2 n → ℝ → ℂ

def weight (d : ℕ) (η : ℝ) := η^(32*d)

def weighted (V : Signal) (d : ℕ) (t j : Fin 3) (l : Fin (2*d) → Fin 2)
    (x : Config 2 (2*d)) (b η : ℝ) : ℂ :=
  (weight d η : ℂ) * V (2*d) t j l x b

def cutoff (R : ℝ) := R^(-(1/10 : ℝ))

structure Test (N : ℝ) (t j : Fin 3) {n : ℕ} (x : Config 2 n) (η : ℝ) : Prop where
  axis : t ≠ j
  pos : 0 < η
  unit : η ≤ 1
  gap : Gap t j η x
  regular : Regular t j (gamma N) x

/-- A common logarithmic upper bound at both signs of a fixed height. -/
def Cost (V : Signal) (N : ℝ) (d : ℕ) (b L : ℝ) : Prop :=
  ∀ (t j : Fin 3) (l : Fin (2*d) → Fin 2) (x : Config 2 (2*d)) (s η : ℝ),
    |s| = b → Test N t j x η → ‖weighted V d t j l x s η‖ ≤ exp L

structure Exact (V : Signal) (L : ℕ → ℝ → ℝ) (N : ℝ) : Prop where
  upper : ∀ d : ℕ, (d : ℝ) ≤ N → ∀ b ∈ Icc (0 : ℝ) (N^16), Cost V N d b (L d b)
  least : ∀ d : ℕ, (d : ℝ) ≤ N → ∀ b ∈ Icc (0 : ℝ) (N^16), ∀ B : ℝ, 0 ≤ B →
    Cost V N d b B → L d b ≤ B

/-- Every height is read, up to the seam error, in one of the allowed
charts. The point table and the sign of the height can depend on the angle. -/
structure Record (V : Signal) (N C : ℝ) (d : ℕ) (F : ℂ → ℂ) : Prop where
  charts : BoundedCharts F N C
  reads : ∀ a, |a| ≤ N^16 → ∀ θ : ℝ,
    ∃ (t j : Fin 3) (l : Fin (2*d) → Fin 2) (x : Config 2 (2*d)) (s η : ℝ),
      |s| = |a| ∧ Test N t j x η ∧
        ‖row F a θ - weighted V d t j l x s η‖ ≤ seamCost N

def spectrum (V : Signal) (N C : ℝ) (d : ℕ) : Family :=
  {a | 1 ≤ d ∧ ∃ F, Record V N C d F ∧ a = coeff (row F 0)}

theorem spectrum_zero (V : Signal) (N C : ℝ) : spectrum V N C 0 = ∅ := by
  ext
  simp [spectrum]

/-- Available charts on all good tables above the cutoff. The second
conclusion also allows reading a prescribed time axis at the center. -/
def Atlas (ν : Law) (V : Signal) (R N C : ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ N →
    ∀ (t j : Fin 3) (h : t ≠ j) (l : Fin (2*d) → Fin 2)
      (x : Config 2 (2*d)) (η : ℝ),
    cutoff R ≤ η → η ≤ 1 → Gap t j η x → Good t j (gamma N) x →
      ∃ F, Record V N C d F ∧
        (∀ θ : ℝ, ‖((weight d η * pointMoment ν R l (rotate h θ x) : ℝ) : ℂ) -
          row F 0 θ‖ ≤ exp (-(N^9))) ∧
        (Regular t j (gamma N / 2) x → ∀ b : ℝ, |b| ≤ N^16 →
          ‖weighted V d t j l x b η - row F b 0‖ ≤ 2 * seamCost N)

/-- Comparing heights without reducing the admissible height interval.
The normalized complex shear parameter ranges over the disk of radius four. -/
structure Slides (V : Signal) (R N C : ℝ) : Prop where
  thin : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ N →
    ∀ (t j : Fin 3) (l : Fin (2*d) → Fin 2) (x : Config 2 (2*d)) (b η : ℝ),
      |b| ≤ N^16 → Test N t j x η → η < 2 * cutoff R →
        ‖weighted V d t j l x b η‖ ≤ 1
  disk : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ N →
    ∀ (t j : Fin 3) (l : Fin (2*d) → Fin 2) (x : Config 2 (2*d)) (b η : ℝ),
      |b| ≤ N^16 → Test N t j x η → 2 * cutoff R ≤ η →
        ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 4) ∧
          (∀ z ∈ ball (0 : ℂ) 4, ‖f z‖ ≤ exp (C*N^17)) ∧
          ∀ a ∈ Icc (0 : ℝ) 1, f a = weighted V d t j l (slide t j (1/16*a) ∘ x) b η

end Angular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
