module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Square

/-! # Normalising a rectangle in magnetic order and height -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree

/-- Each height admits a supporting line of quantised slope. -/
def Supports (g : ℕ → ℝ → ℝ) (N : ℝ) : Prop :=
  ∀ k : ℕ, (k:ℝ) ≤ N → ∀ t ∈ Set.Icc (0:ℝ) (N^16),
    ∃ m : ℤ, ∀ u ∈ Set.Icc (0:ℝ) (N^16),
      g k t + 4 * (m:ℝ) * (u-t) ≤ g k u

/-- Convexity in the order variable at every allowed height. -/
def InOrder (g : ℕ → ℝ → ℝ) (N : ℝ) : Prop :=
  ∀ k : ℕ, (k:ℝ)+2 ≤ N → ∀ t ∈ Set.Icc (0:ℝ) (N^16),
    2 * g (k+1) t ≤ g k t + g (k+2) t

def rise : ℝ := 1/10000000000

theorem rise_pos : 0 < rise := by unfold rise; norm_num

def height (j : ℕ) (s : ℝ) (y : ℕ) := s * (2*(j:ℝ)+y)

def residual (g : ℕ → ℝ → ℝ) (j : ℕ) (s p : ℝ) (z : Node) :=
  g (j+z.1) (height j s z.2) / (p*s) - ((j:ℝ)+z.1) * (2*(j:ℝ)+z.2)

theorem height_bounds {j y : ℕ} {s b : ℝ} (hs : 0 < s) (hb : b = s * (2*j))
    (hy : y ≤ 2*j) : height j s y ∈ Set.Icc b (2*b) := by
  have hy' : (y:ℝ) ≤ 2*(j:ℝ) := by exact_mod_cast hy
  unfold height
  exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) y], by nlinarith⟩

theorem height_succ (j y : ℕ) (s : ℝ) :
    height j s (y+1) = height j s y + s := by
  unfold height
  push_cast
  ring

theorem slope_gap {p : ℝ} (hp : 0 < p) (hu : p ≤ 7/2) (m n : ℤ) (x : ℝ) :
    1/7 ≤ |(4*(n:ℝ)/p-(x+1)) - (4*(m:ℝ)/p-x)| := by
  by_cases h : n ≤ m
  · have h' : (n:ℝ) ≤ m := by exact_mod_cast h
    have hq := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 4)) hp.le
    linarith only [hq, neg_le_abs ((4*(n:ℝ)/p-(x+1)) - (4*(m:ℝ)/p-x))]
  · have h' : (m:ℝ) + 1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
    have hq : 8/7 ≤ 4*(n:ℝ)/p - 4*(m:ℝ)/p := by
      rw [← sub_div, le_div_iff₀ hp]
      linarith
    linarith only [hq, le_abs_self ((4*(n:ℝ)/p-(x+1)) - (4*(m:ℝ)/p-x))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree
end
