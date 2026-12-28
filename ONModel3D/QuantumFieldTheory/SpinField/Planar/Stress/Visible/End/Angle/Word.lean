module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Angle.Test

/-! Differentiate any single leg of a word. Summing over the
distinguished leg produces another finite table of valid words,
indexed by the dependent sum of their label sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open Insertion.Radial (Space plane plane_add plane_deriv plane_zero plane_mulVec planeFrame
  plane_orthogonal turn turn_state Good state)
variable {ι : Type} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {i j : Fin 3} {n : ℕ} {f : Fin n → RealTest} {a : Block} {A : Table ι}

def angleLeg (i j : Fin 3) (f : Fin n → RealTest) (k : Fin n) : Fin n → RealTest :=
  Function.update f k (angleTest i j (f k))

theorem angleLeg_support (i j : Fin 3) (f : Fin n → RealTest) (k a : Fin n) :
    tsupport ⇑(angleLeg i j f k a) ⊆ tsupport ⇑(f a) := by
  by_cases ha : a = k
  · subst a
    rw [angleLeg, Function.update_self]
    exact angleTest_support i j _
  rw [angleLeg, Function.update_of_ne ha]

theorem Valid.angleLeg (hf : Valid f) (i j : Fin 3) (k : Fin n) :
    Valid (Window.angleLeg i j f k) where
  compact a := (hf.compact a).of_isClosed_subset (isClosed_tsupport _)
    (angleLeg_support i j f k a)
  inside a y h := hf.inside a y (angleLeg_support i j f k a h)
  disjoint := fun a b hab => (hf.disjoint hab).mono
    (angleLeg_support i j f k a) (angleLeg_support i j f k b)

theorem angleLeg_place (i j : Fin 3) (Δ : ℝ) (r : Spacing)
    (f : Fin n → RealTest) (k : Fin n) :
    angleLeg i j (placeTest Δ r 0 ∘ f) k = placeTest Δ r 0 ∘ angleLeg i j f k := by
  funext l
  by_cases h : l = k
  · subst l
    simp only [angleLeg, Function.comp_apply, Function.update_self, angleTest_place]
  simp only [angleLeg, Function.comp_apply, Function.update_of_ne h]

def Block.angle (a : Block) (i j : Fin 3) (k : Fin a.n) : Block :=
  ⟨a.n, a.l, angleLeg i j a.f k⟩

theorem Block.valid.angle (ha : a.valid) (i j : Fin 3) (k : Fin a.n) :
    (a.angle i j k).valid := Valid.angleLeg ha i j k

namespace Table

def angle (A : Table ι) (i j : Fin 3) : Table (Σ k, Fin (A.term k).n) :=
  ⟨fun k => (A.term k.1).angle i j k.2, fun k => A.coeff k.1⟩

theorem valid.angle (ha : A.valid) (i j : Fin 3) : (A.angle i j).valid :=
  fun k => (ha k.1).angle i j k.2

theorem angle_approx (A : Table ι) (i j : Fin 3) (Δ : ℝ) (r : Spacing) :
    (A.approx Δ r 0).angle i j = (A.angle i j).approx Δ r 0 := by
  simp only [angle, Block.angle, approx, mul, place, map, Block.map, angleLeg_place]

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
