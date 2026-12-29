module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Basic

/-! # One-step transfer ratios and linearity of open path weights -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

variable {I : Type*} [Fintype I]

/-- The ratio of a step preceded by a matrix insertion to the original step. -/
def ratio (K X : Matrix I I ℂ) (i j : I) : ℂ :=
  (X*K) i j / K i j

omit [Fintype I] in
/-- Read a function on the two vertices of step `p`, returning zero outside the path. -/
def atStep (h : ℕ) (f : I → I → ℂ) (p : ℕ) (x : Fin (h+1) → I) : ℂ :=
  if hp : p < h then f (x ⟨p, Nat.lt_succ_of_lt hp⟩) (x ⟨p+1, Nat.succ_lt_succ hp⟩) else 0

omit [Fintype I] in
theorem atStep_fin (h : ℕ) (f : I → I → ℂ) (i : Fin h) (x : Fin (h+1) → I) :
    atStep h f i.val x = f (x i.castSucc) (x i.succ) := by
  rw [atStep, dite_eq_left i.isLt]
  rfl

variable [DecidableEq I]

theorem openPath_add (K : Matrix I I ℂ) (h : ℕ) (f g : (Fin (h+1) → I) → ℂ) :
    openPath K h (f+g) = openPath K h f + openPath K h g := by
  simp only [openPath, Pi.add_apply, mul_add, Matrix.single_add, Finset.sum_add_distrib]

theorem openPath_smul (K : Matrix I I ℂ) (h : ℕ) (c : ℂ) (f : (Fin (h+1) → I) → ℂ) :
    openPath K h (c • f) = c • openPath K h f := by
  ext i j
  rw [openPath_apply, Matrix.smul_apply, openPath_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [smul_eq_mul, mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
