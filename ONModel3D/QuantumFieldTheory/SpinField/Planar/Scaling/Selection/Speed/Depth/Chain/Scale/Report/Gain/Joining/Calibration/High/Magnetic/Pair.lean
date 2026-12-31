module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Ordinary

/-! The bounded Laurent solution extracts the nonprincipal part of a
real one-sided renewal once the leading multiple is fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network.Flow.Slot
open Letter.Period Letter.Period.Magnetic Germ

variable {κ : Type} [Fintype κ] {l : Loop Empty κ} {a q : ℝ}
    {w : ℕ → κ → ℝ} {b : κ → ℝ} {v : ℕ → ℝ}

theorem real_split (hr : l.Regular) (ha : 1 < a)
    (hy : ∀ n ≤ (0:ℤ), l.source 0 n = 0) (ht : ∀ n < (0:ℤ), l.direct 0 n = 0)
    (h : l.Ordinary a w b v q) (n : ℕ) :
    v n = a^n * q + l.solution 0 n := by
  have h₁ (k : ℤ) (hk : k ≤ 0) : Grid.rows Constant.base 0 l.source k = 0 := by
    funext i
    rw [Grid.rows,Grid.vector,Constant.coefficient,hy _ hk,Pi.zero_apply,map_zero,Pi.zero_apply]
  have h₂ (k : ℤ) (hk : k < 0) : Grid.scalar Constant.base 0 l.direct k = 0 := by
    rw [Grid.scalar,Constant.coefficient,ht _ hk,map_zero]
  have he := (h.forward (a := fun _ => a)).split h₁ h₂ hr analyticAt_const ha n
  simp only [Grid.scalar,Constant.coefficient,← map_pow,← map_mul,← map_add] at he
  exact (Constant.residue _).symm.trans ((congrArg
    (Separated.residue (M := 0) (F := Constant.base) (fun i => i.elim)) he).trans
    (Constant.residue _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
