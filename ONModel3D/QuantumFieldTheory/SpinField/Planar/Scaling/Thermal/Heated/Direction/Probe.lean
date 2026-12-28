module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Direction.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Direction.Stencil

/-! Differentiation of the averaged heat probe, with the physical
magnetic denominator held fixed. Only the final estimate pays for
this denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Direction

open Heat MeasureTheory Set
open QFTInfra.Foundation (Point)

variable {n k : ℕ} {x R B c : ℝ} {F : Family} {z : Point 2} {ρ : Point 2 → ℝ}

def column (F : Family) (c : ℝ) (k : ℕ) (x : ℝ) :=
  (x * mean F k x + (k:ℝ) * mean F (k-1) x) / c

theorem inside (hx : x ∈ Icc (0:ℝ) 1) : x ∈ interval :=
  ⟨(by norm_num : (-1:ℝ) < 0).trans_le hx.1,hx.2.trans_lt one_lt_two⟩

theorem Bounds.column_derivative (h : Bounds n B F) (hk : k < n) (hx : x ∈ interval) (c : ℝ) :
    HasDerivAt (column F c k) (column F c (k+1) x) x := by
  have he := (hasDerivAt_id' x).mul (h.differentiate hk hx)
  cases k with
  | zero =>
    convert he.div_const c using 1
    · funext y
      simp [column]
    · simp [column,add_comm]
  | succ k =>
    have hd := (h.differentiate (show k < n by omega) hx).const_mul (↑(k+1:ℕ) : ℝ)
    convert (he.add hd).div_const c using 1
    · funext y
      simp only [column,Pi.add_apply,Pi.mul_apply,Nat.add_sub_cancel]
    · simp only [column,Nat.add_sub_cancel,Nat.cast_succ]
      ring

theorem Bounds.column_bound (h : Bounds n B F) (hk : k ≤ n) (hx : x ∈ Icc (0:ℝ) 1)
    (hc : 0 < c) : ‖column F c k x‖ ≤ (1+(k:ℝ)) * B / c := by
  rw [column,norm_div,Real.norm_of_nonneg hc.le,add_mul]
  refine div_le_div_of_nonneg_right ((norm_add_le ..).trans ?_) hc.le
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hx.1,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact add_le_add (mul_le_mul hx.2 (h.average hk (inside hx)) (norm_nonneg _) zero_le_one)
    (mul_le_mul_of_nonneg_left (h.average (Nat.sub_le _ _ |>.trans hk) (inside hx))
      (Nat.cast_nonneg _))

theorem Bounds.probe (h : Bounds (n+3) B F) (hc : 0 < c) (hR : 0 < R)
    (he : ∀ x ∈ Icc (0:ℝ) 1, ∀ v ∈ Ball.unit, ρ (z + (R*x) • v) = F 0 x v / c) :
    Probe n ((1+↑(n+2:ℕ)) * B / c) (localProbe volume (Ball.weight z R) ρ) := by
  refine stencil (column F c) ?_ (fun _ hk _ hx => h.column_derivative hk (inside hx) _)
    (fun _ hx => h.column_bound (by omega) hx hc)
  intro x hx
  by_cases h₀ : x = 0
  · simp [column,h₀,localProbe]
  have h₁ := lt_of_le_of_ne hx.1 (Ne.symm h₀)
  have hi : (∫ v in Ball.unit, ρ (z + (R*x) • v)) =
      ∫ v in Ball.unit, F 0 x v / c := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet Ball.unit from measurableSet_closedBall)]
      with v hv using he x hx v hv
  rw [localProbe,Ball.rescale z hR h₁,hi,integral_div,column,mean]
  simp only [Nat.cast_zero,zero_mul,add_zero,mul_div_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Direction
