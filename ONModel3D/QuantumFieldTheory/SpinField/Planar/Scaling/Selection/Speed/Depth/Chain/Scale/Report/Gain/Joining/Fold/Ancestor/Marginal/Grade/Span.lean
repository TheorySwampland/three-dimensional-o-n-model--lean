module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Interpolation


/-! Keep the physical degree and the number of potential insertions together. At fixed depth n each insertion has a positive degree at most n. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade

open Finset PowerSeries WordJet
open scoped Classical

abbrev Pair := Direction × (ℝ → Direction)
def mono (r : ℝ) (k : ℕ) : Direction := C r * X ^ k
def basis (j i : ℕ) : Pair := (X ^ j,fun t => mono (t ^ j) i)

def basic (n : ℕ) : Set Pair :=
  {x | ∃ j i, i ≤ j ∧ j ≤ n*i ∧ basis j i = x}

def span (n : ℕ) := Submodule.span ℝ (basic n)

variable {n i j : ℕ} {x y : Pair}

theorem generator (hl : i ≤ j) (hh : j ≤ n*i) : basis j i ∈ span n :=
  Submodule.subset_span (show basis j i ∈ basic n from ⟨j,i,hl,hh,rfl⟩)

theorem mono_mul (r s : ℝ) (i j : ℕ) :
    mono r i * mono s j = mono (r*s) (i+j) := by
  rw [mono,mono,mono,map_mul,pow_add,mul_mul_mul_comm]

theorem basis_mul (j i k l : ℕ) : basis j i * basis k l = basis (j+k) (i+l) := by
  apply Prod.ext
  · exact (pow_add _ _ _).symm
  funext t
  exact (mono_mul (t^j) (t^k) i l).trans (by rw [← pow_add]; rfl)

theorem mul (hx : x ∈ span n) (hy : y ∈ span n) : x*y ∈ span n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,i,h₁,h₂,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k,l,h₃,h₄,rfl⟩ := hy
      rw [basis_mul]
      exact generator (Nat.add_le_add h₁ h₃) (by rw [Nat.mul_add]; exact Nat.add_le_add h₂ h₄)
    | zero => rw [mul_zero]; exact (span n).zero_mem
    | add _ _ _ _ ha hb => rw [mul_add]; exact (span n).add_mem ha hb
    | smul c _ _ h => rw [mul_smul_comm]; exact (span n).smul_mem c h
  | zero => rw [zero_mul]; exact (span n).zero_mem
  | add _ _ _ _ ha hb => rw [add_mul]; exact (span n).add_mem ha hb
  | smul c _ _ h => rw [smul_mul_assoc]; exact (span n).smul_mem c h

theorem one (n : ℕ) : (1 : Pair) ∈ span n := by
  have he : basis 0 0 = 1 := by
    apply Prod.ext
    · exact pow_zero _
    funext t
    change mono (t^0) 0 = 1
    rw [mono,pow_zero,pow_zero,map_one,one_mul]
  rw [← he]
  exact generator le_rfl (Nat.zero_le _)

theorem power (hx : x ∈ span n) (k : ℕ) : x^k ∈ span n := by
  induction k with
  | zero => rw [pow_zero]; exact one _
  | succ k ih => rw [pow_succ]; exact mul ih hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade
end
