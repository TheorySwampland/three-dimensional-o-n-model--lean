module

public import ONModel3D.StatisticalMechanics.Susceptibility.Gram.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Optimal.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Removal.Result

/-! At a minimal maximizer the response to a signed source has constant sign along active edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bond

open MeasureTheory Finset QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain (variance spread)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  {g : Bridge.Graph I E} {f q : I → ℝ}

variable {g₀ : Bridge.Graph I E}

def positive (g : Bridge.Graph I E) (q f : I → ℝ) :=
  univ.filter fun x => 0 < spread g f q x

omit [DecidableEq I] in
theorem mem_positive (x : I) : x ∈ positive g q f ↔ 0 < spread g f q x := by
  simp [positive]

theorem Best.ne_zero (h : Best g₀ g q f) (x : I) (hx : 0 < q x) : spread g f q x ≠ 0 := by
  have hl := (Removal.strict h.nonneg h.min hx).trans_le (Gram.entry g q f x x)
  rw [Removal.self h.nonneg f x] at hl
  intro he
  rw [he] at hl
  exact (by norm_num at hl)

theorem Best.active (h : Best g₀ g q f) (e : E) (he : 0 < g.weaken q e) :
    g.left e ∈ positive g q f ↔ g.right e ∈ positive g q f := by
  rw [Bridge.Graph.weaken] at he
  have hl := pos_of_mul_pos_left he (Real.sqrt_nonneg _)
  have hx := Real.sqrt_pos.mp (pos_of_mul_pos_right hl (g.nonneg e))
  have hy := Real.sqrt_pos.mp (pos_of_mul_pos_right he hl.le)
  have hj := pos_of_mul_pos_left hl (Real.sqrt_nonneg _)
  have hp := mul_nonneg two_pos.le (Optimal.change_nonneg h e hj)
  have hk := (hp.trans (Removal.bound h.nonneg h.min _ _)).trans (Gram.entry g q f _ _)
  have h1 := h.ne_zero _ hx
  have h2 := h.ne_zero _ hy
  rw [mem_positive,mem_positive]
  constructor
  · intro h0
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hk (mul_pos two_pos h0)) h2.symm
  intro h0
  have h3 := nonneg_of_mul_nonneg_left hk h0
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right h3 two_pos) h1.symm

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bond
end
