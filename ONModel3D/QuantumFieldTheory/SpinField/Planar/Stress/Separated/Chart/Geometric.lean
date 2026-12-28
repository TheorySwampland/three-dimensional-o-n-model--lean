module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.GridProduct

/-!
# Bounded interpolation throughout a fixed complex box

Consecutive interpolants reproduce the previous polynomial. Applying
the tensor operator only to their residuals on the grid and summing the
resulting geometric estimates avoids degree-dependent complex bounds.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart

open Critical Metric Finset Function


variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Exponential accuracy throughout the usable degree range on a box. -/
def Geometric (a : Spacing) (s A q : ℝ) (F : (ι → ℂ) → ℂ) : Prop :=
  ∀ m : ℕ, 0 < m → (m : ℝ) * a.val ≤ s → ∀ z, (∀ i, z i ∈ Grid a s) →
    ‖regular a s m F z - F z‖ ≤ A * q ^ m

variable {a : Spacing} {s A q M : ℝ} {m : ℕ} {F : (ι → ℂ) → ℂ} {z : ι → ℂ}

theorem Geometric.mono (hF : Geometric a s A q F) (hA : 0 ≤ A) (hq : 0 ≤ q)
    {B p : ℝ} (hB : A ≤ B) (hp : q ≤ p) : Geometric a s B p F := by
  intro m hm h z hz
  exact (hF m hm h z hz).trans (mul_le_mul hB (pow_le_pow_left₀ hq hp m)
    (by positivity) (hA.trans hB))

theorem Geometric.step (hF : Geometric a s A q F) (hA : 0 ≤ A) (hq : 0 ≤ q)
    (hq' : dimensionCost ι * q ≤ 1 / 2) (hm : 0 < m) (h : ((m + 1 : ℕ) : ℝ) * a.val ≤ s)
    (hz : ∀ i, ‖z i‖ ≤ s) :
    ‖regular a s (m + 1) F z - regular a s m F z‖ ≤
      dimensionCost ι * A * (1 / 2) ^ m := by
  have hm' : (m : ℝ) * a.val ≤ s :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ m)) a.property.le).trans h
  have hG (y : ι → ℂ) (hy : ∀ i, y i ∈ Grid a s) :
      ‖F y - regular a s m F y‖ ≤ A * q ^ m := by
    rw [norm_sub_rev]
    exact hF m hm hm' y hy
  have hb := regular_bound (F := fun y => F y - regular a s m F y) (Nat.succ_pos m) h
    (by positivity) hG hz
  rw [← regular_sub, regular_reproduce (Nat.succ_pos m) h hm (Nat.le_succ m)] at hb
  have hd := dimensionCost_pos ι
  refine hb.trans ?_
  rw [pow_succ', show dimensionCost ι * dimensionCost ι ^ m * (A * q ^ m) =
    dimensionCost ι * A * (dimensionCost ι * q) ^ m by rw [mul_pow]; ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq' m) (by positivity)

/-- The bound does not depend on the spacing or on the chosen degree. -/
theorem Geometric.bound (hF : Geometric a s A q F) (hA : 0 ≤ A) (hq : 0 ≤ q)
    (hq' : dimensionCost ι * q ≤ 1 / 2) (hM : 0 ≤ M)
    (hb : ∀ y, (∀ i, y i ∈ Grid a s) → ‖F y‖ ≤ M)
    (hm : 0 < m) (h : (m : ℝ) * a.val ≤ s) (hz : ∀ i, ‖z i‖ ≤ s) :
    ‖regular a s m F z‖ ≤ dimensionCost ι * (M + A) := by
  have hd := dimensionCost_pos ι
  have hsum : ‖regular a s m F z‖ ≤ dimensionCost ι * M +
      dimensionCost ι * A * (1 - (1 / 2) ^ (m - 1)) := by
    induction m, hm using Nat.le_induction with
    | base =>
      simpa using regular_bound (show 0 < (1 : ℕ) from Nat.one_pos) h hM hb hz
    | succ m hm ih =>
      have hm' : (m : ℝ) * a.val ≤ s :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ m)) a.property.le).trans h
      have hstep := hF.step hA hq hq' hm h hz
      refine (norm_le_norm_sub_add _ _).trans ((add_le_add hstep (ih hm')).trans_eq ?_)
      rw [Nat.add_sub_cancel, show (1 / 2 : ℝ) ^ m = (1 / 2) ^ (m - 1) * (1 / 2) by
        rw [← pow_succ, Nat.sub_add_cancel hm]]
      ring
  have hpos : 0 ≤ dimensionCost ι * A * (1 / 2 : ℝ) ^ (m - 1) := by positivity
  linarith only [hsum, hpos]

/-- The largest degree that fits in the box converts the geometric
accuracy to an exponential in inverse physical spacing. -/
theorem floor_power_bound (a : Spacing) (s : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) :
    q ^ ⌊s / a.val⌋₊ ≤ 2 * Real.exp (-(s * Real.log 2) / a.val) := by
  let m := ⌊s / a.val⌋₊
  refine (pow_le_pow_left₀ hq hq' m).trans ?_
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hle := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (s / a.val)).le hlog.le
  have hexp : (1 / 2 : ℝ) ^ m = Real.exp (m * (-Real.log 2)) := by
    rw [Real.exp_natCast_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  rw [hexp]
  calc
    _ ≤ Real.exp (Real.log 2 + -(s * Real.log 2) / a.val) := by
      apply Real.exp_le_exp.mpr
      rw [show -(s * Real.log 2) / a.val = -(s / a.val * Real.log 2) by ring]
      change s / a.val * Real.log 2 ≤ ((m : ℝ) + 1) * Real.log 2 at hle
      linarith
    _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart
end
