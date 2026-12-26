module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Damp
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor.Definition

/-! A site reading in a block covariance and its pullback to replicated slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick

open Finset Function MeasureTheory Filter Stiffness Stiffness.Predict Large.Wick Large.Radial
open LeeYang (prior)
open scoped InnerProductSpace Topology

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
  {J : V → V → ℝ} {h : V → SpinSpace N} {B : V → Matrix (Fin N) (Fin N) ℝ}

variable {d : V → ℝ} {τ : Type} [Fintype τ] [DecidableEq τ]
  {G : V × Fin N → V × Fin N → ℝ}

def pullback (π : τ → V) (G : V × Fin N → V × Fin N → ℝ) (p q : τ × Fin N) :=
  G (π p.1,p.2) (π q.1,q.2)

def offset (π : τ → V) (G : V × Fin N → V × Fin N → ℝ)
    (l : V × Fin N → ℝ) (a : τ) (k : Fin N) := ∑ y, G (π a,k) y * l y

theorem place_left (x : V) (z : Fin N → ℝ) (l : V × Fin N → ℝ) :
    gram G (place x z) l = ∑ k, z k * ∑ y, G (x,k) y * l y := by
  rw [gram, Fintype.sum_prod_type]
  simp [place,ite_mul,Finset.mul_sum,mul_assoc]

theorem place_both (x y : V) (z z' : Fin N → ℝ) :
    gram G (place x z) (place y z') =
      ∑ k, ∑ l, z k * G (x,k) (y,l) * z' l := by
  rw [place_left]
  simp [place,Fintype.sum_prod_type,mul_ite,Finset.mul_sum,mul_assoc]

omit [DecidableEq V] in
theorem gram_swap (hG : ∀ p q, G p q = G q p) (f g : V × Fin N → ℝ) :
    gram G f g = gram G g f := by
  rw [gram,gram,Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hG j i]; ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick
end
