module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Band

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Discrete internal and spatial characters of a radial vector. The tests
are point words, so no action on a quotient space needs to be chosen. -/

variable {n : ℕ}

/-- Each of the two real spin components occurs with even multiplicity. -/
def Balanced (l : Fin n → Fin 2) : Prop :=
  ∀ j : Fin 2, (∏ k, if l k = j then (-1:ℝ) else 1) = 1

/-- Spatial inversion leaves the punctured unit ball invariant. -/
theorem good_neg {z : Config 2 n} (h : Good z) : Good (-z) := by
  exact ⟨fun _ _ he => h.1 (neg_inj.mp he),fun i => neg_ne_zero.mpr (h.2.1 i),
    fun i => by rw [Pi.neg_apply,Geometry.radius_neg]; exact h.2.2 i⟩

def antipode (a : Word) : Word := (good_neg a.good).word a.label

@[simp] theorem antipode_twice (a : Word) : antipode (antipode a) = a := by
  cases a
  simp [antipode,Good.word]
  exact neg_neg _

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

/-- Vanishing against all nontrivial internal sign characters. -/
def Internal (x : Space G Δ) : Prop :=
  ∀ a : Word, ¬Balanced a.label → ⟪x,vector G Δ a⟫_ℝ = 0

def SpatialEven (x : Space G Δ) : Prop :=
  ∀ a : Word, ⟪x,vector G Δ (antipode a)⟫_ℝ = ⟪x,vector G Δ a⟫_ℝ

def SpatialOdd (x : Space G Δ) : Prop :=
  ∀ a : Word, ⟪x,vector G Δ (antipode a)⟫_ℝ = -⟪x,vector G Δ a⟫_ℝ

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
