module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Spatial

/-! The spatial action keeps the spin labels fixed and commutes with
every radial contraction. The same transformation acts in both slots
of the real magnetic pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube

open Critical QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open scoped InnerProductSpace

def word (g : Element) (a : Word) : Word :=
  (a.good.spatial (orthogonal g)).word a.label

theorem length (g : Element) (a : Word) : (word g a).length = a.length := rfl

theorem label (g : Element) (a : Word) : (word g a).label = a.label := rfl

theorem point (g : Element) (a : Word) :
    (word g a).point = (matrix g).mulVec ∘ a.point := rfl

private theorem word_congr {n : ℕ} {x y : Config 2 n} (hx : Good x) (hy : Good y)
    (l : Fin n → Fin 2) (h : x = y) : hx.word l = hy.word l := by
  subst y
  rfl

theorem word_one (a : Word) : word 1 a = a := by
  apply word_congr (a.good.spatial (orthogonal 1)) a.good a.label
  funext i
  rw [Function.comp_apply, matrix_one, Matrix.one_mulVec]

theorem word_mul (g h : Element) (a : Word) : word (g * h) a = word g (word h a) := by
  apply word_congr (a.good.spatial (orthogonal (g * h))) ((word h a).good.spatial (orthogonal g))
    a.label
  funext i
  change (matrix (g * h)).mulVec (a.point i) = (matrix g).mulVec ((matrix h).mulVec (a.point i))
  rw [matrix_mul, Matrix.mulVec_mulVec]

instance : MulAction Element Word where
  smul := word
  one_smul := word_one
  mul_smul := word_mul

theorem word_shrink (g : Element) {t : ℝ} (ht : UnitRadius t) (a : Word) :
    word g (ht.word a) = ht.word (word g a) := by
  apply word_congr ((ht.word a).good.spatial (orthogonal g))
    ((word g a).good.shrink ht.1 ht.2) a.label
  funext i
  change (matrix g).mulVec (t • a.point i) = t • (matrix g).mulVec (a.point i)
  rw [Matrix.mulVec_smul]

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

theorem vector_word (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (g : Element) (a : Word) :
    vector G Δ (word g a) = shifted G Δ (matrix g) a := by
  rw [shifted, state, dite_eq_left (a.good.spatial (orthogonal g))]
  rfl

theorem inner_word (hc : G.IsConformal (fun _ => Δ)) (g : Element) (a b : Word) :
    ⟪vector G Δ (word g a),vector G Δ (word g b)⟫_ℝ =
      ⟪vector G Δ a,vector G Δ b⟫_ℝ := by
  rw [vector_word, vector_word, shifted_inner hc (orthogonal g)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube
end
