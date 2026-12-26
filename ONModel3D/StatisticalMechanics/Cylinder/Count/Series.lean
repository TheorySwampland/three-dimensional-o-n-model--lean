module

public import ONModel3D.StatisticalMechanics.Cylinder.Definition

/-! Discrete spectra with natural multiplicities. The weighted masses include one factor of the exponential coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count

open Set

variable {ι κ : Type} {B M : ℝ}

structure Series (ι : Type) where
  m : ι → ℕ
  x : ι → ℝ

namespace Series

variable (s : Series ι)

def weight (i : ι) := (s.m i : ℝ) * s.x i

def test (f : ℝ → ℝ) := ∑' i, s.weight i * f (s.x i)

def moment (k : ℕ) := s.test (fun x => x ^ k)

def Counts (a b : ℝ) (n : ℕ) : Prop :=
  HasSum (fun i : {i : ι // s.x i ∈ Ioo a b} => s.m i.val) n

structure Control (B M : ℝ) : Prop where
  point : ∀ i, s.m i ≠ 0 → s.x i ∈ Icc 0 B
  finite : Summable s.weight
  bound : (∑' i, s.weight i) ≤ M

theorem moment_zero : s.moment 0 = ∑' i, s.weight i := by
  simp [moment, test]

theorem moment_eq (k : ℕ) :
    s.moment k = ∑' i, (s.m i : ℝ) * s.x i ^ (k + 1) := by
  simp only [moment, test, weight, mul_assoc, pow_succ']

theorem weight_zero {i : ι} (hi : s.m i = 0) : s.weight i = 0 := by
  simp [weight, hi]

theorem Control.nonneg {s : Series ι} (h : s.Control B M) (i : ι) : 0 ≤ s.weight i := by
  by_cases hi : s.m i = 0
  · exact (s.weight_zero hi).symm.le
  exact mul_nonneg (Nat.cast_nonneg _) (h.point i hi).1

end Series

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count
end
