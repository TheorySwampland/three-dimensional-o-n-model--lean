module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Lipschitz

/-! Factor out the active magnetic test. All remaining factors are
unchanged when only the marked position rotates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

variable {n : ℕ} {f : Fin (n+1) → SpinTest 2} {x : Point 2} {i : Fin (n+1)}
  {l : Fin (n+1) → Fin 2} {y : Config 2 (n+1)} {u C : ℝ} {j : ℕ}

def supports (f : Fin (n+1) → SpinTest 2) (b : Fin (n+1)) := tsupport ⇑(f b)

def fixedFactor (j : ℕ) (f : Fin (n+1) → SpinTest 2) (x : Point 2) (i : Fin (n+1))
    (l : Fin (n+1) → Fin 2) (y : Config 2 (n+1)) : ℝ :=
  gate j x i y * ∏ b, f (i.succAbove b) (y (i.succAbove b)) (l (i.succAbove b))

def factor (j : ℕ) (f : Fin (n+1) → SpinTest 2) (x : Point 2) (i : Fin (n+1))
    (l : Fin (n+1) → Fin 2) (y : Config 2 (n+1)) : ℝ :=
  fixedFactor j f x i l y * f i (y i) (l i)

def frozen (j : ℕ) (f : Fin (n+1) → SpinTest 2) (x : Point 2) (i : Fin (n+1))
    (l : Fin (n+1) → Fin 2) (y : Config 2 (n+1)) : ℝ :=
  fixedFactor j f x i l y * f i x (l i)

theorem factor_eq (j : ℕ) (f : Fin (n+1) → SpinTest 2) (x : Point 2)
    (i : Fin (n+1)) (l : Fin (n+1) → Fin 2) (y : Config 2 (n+1)) :
    factor j f x i l y = gate j x i y * ∏ b, f b (y b) (l b) := by
  rw [factor, fixedFactor, Fin.prod_univ_succAbove (fun b => f b (y b) (l b)) i]
  ring

theorem fixedFactor_move (j : ℕ) (f : Fin (n+1) → SpinTest 2) (x : Point 2)
    (i : Fin (n+1)) (l : Fin (n+1) → Fin 2) (y : Config 2 (n+1)) (k : Fin 3) :
    fixedFactor j f x i l (move x k i y) = fixedFactor j f x i l y := by
  simp [fixedFactor, gate_move, move_apply, Fin.succAbove_ne]

theorem frozen_move (j : ℕ) (f : Fin (n+1) → SpinTest 2) (x : Point 2)
    (i : Fin (n+1)) (l : Fin (n+1) → Fin 2) (y : Config 2 (n+1)) (k : Fin 3) :
    frozen j f x i l (move x k i y) = frozen j f x i l y := by
  rw [frozen, fixedFactor_move, frozen]

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
