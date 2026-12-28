module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Partition
import Mathlib.Tactic.Linarith

/-! Interleave inward and outward logarithmic shells and their twelve
coordinate channels. The index divided by 24 differs from the absolute
logarithmic radius by a bounded amount. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical

def rank : ℤ → ℕ
  | .ofNat k => 2*k
  | .negSucc k => 2*k+1

theorem rank_injective : Function.Injective rank := by
  rintro (u|u) (v|v) h <;> simp only [rank] at h
  · exact congrArg Int.ofNat (by omega)
  · omega
  · omega
  · exact congrArg Int.negSucc (by omega)

def axis : Channel ≃ Fin 12 :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def pack (d : ℤ × Channel) : ℕ :=
  12 * rank d.1 + (axis d.2).val

def unpack := Function.invFun pack

theorem pack_injective : Function.Injective pack := by
  intro p q h
  have hp := (axis p.2).isLt
  have hq := (axis q.2).isLt
  unfold pack at h
  exact Prod.ext (rank_injective (by omega)) (axis.injective (Fin.ext (by omega)))

@[simp] theorem unpack_pack (d : ℤ × Channel) : unpack (pack d) = d :=
  Function.leftInverse_invFun pack_injective d

def interval : ℝ := 1/24

theorem interval_pos : 0 < interval := by norm_num [interval]

theorem pack_bounds (d : ℤ) (c : Channel) :
    |(d:ℝ)| - 1 ≤ (pack (d,c):ℝ) * interval ∧
    (pack (d,c):ℝ) * interval ≤ |(d:ℝ)| + 1 := by
  have h : (axis c).val < 12 := (axis c).isLt
  have l : (0:ℝ) ≤ (axis c).val := Nat.cast_nonneg _
  have u : ((axis c).val:ℝ) < 12 := by exact_mod_cast h
  unfold pack interval
  cases d with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),
      Nat.cast_add,Nat.cast_mul,rank,Nat.cast_ofNat]
    constructor <;> linarith only [l,u]
  | negSucc k =>
    simp only [Int.cast_negSucc,abs_neg,abs_of_nonneg (show (0:ℝ) ≤ k+1 by positivity),
      rank,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    constructor <;> linarith only [l,u]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
end
