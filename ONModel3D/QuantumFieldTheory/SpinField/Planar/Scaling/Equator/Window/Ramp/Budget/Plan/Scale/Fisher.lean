module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Restore
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-! Convert the actual finite-volume prediction coefficient into the
near-wall cost. The normalized price of the entire neighborhood is at
most one, so the Fisher comparison can always use the same allowance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

open NonGaussian Threshold Filter

variable {ν : State} {α C N h x K U : ℝ} {r R J f : ℕ}

theorem Growth.local_volume (a : Growth ν α C) (hr : 1 ≤ r) :
    boxSum ν r / ((r:ℝ)+1)^3 ≤ C * axial ν r := by
  rw [div_le_iff₀ (by positivity)]
  refine (a.volume hr).2.trans ?_
  rw [mul_comm _ (axial ν r),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (le_add_of_nonneg_right zero_le_one) 3) (mul_nonneg a.constant_pos.le (axial_pos a.free _).le)

theorem eventually_local (ha : 0 < α) (C K U : ℝ) :
    ∀ᶠ N : ℝ in atTop, U * C * allowance α C K N ≤ 1 := by
  have hm := half_pos (margin_pos ha)
  filter_upwards [eventually_gt_atTop 0,(tendsto_rpow_atTop hm).eventually_ge_atTop
    (U*C*(C^3*(2*K)^2))] with N hn hu
  rw [allowance,Real.rpow_neg hn.le,← mul_assoc,← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos hn _),one_mul]
  exact hu

theorem Level.local_price (t : Level ν α C N h r x)
    (hk : 1 ≤ K) (hr : K * N^(sigma α h) ≤ r)
    (he : (R:ℝ)/r = N) (hU : 0 ≤ U) :
    U * whitePrice ν α R r * boxSum ν (nearRadius r N α h K x) ≤
      U * C * whiteCost ν R r N α h K x := by
  obtain ⟨hi,hj,_⟩ := t.near hk hr t.start
  have hu := (Nat.cast_le.mpr hj : (nearRadius r N α h K x : ℝ) ≤ radius r N x).trans
    ((radius_bound t.inner t.large.le t.start).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le t.large.le (le_add_of_nonneg_right t.width.le))
      (Nat.cast_nonneg _)))
  have hz := density_pos t.growth.free α t.inner (outer_pos t.inner he t.large.le)
  have hm := (t.growth.volume hi).2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 3)
      (axial_pos t.growth.free _).le) t.growth.constant_pos.le)
  exact (mul_le_mul_of_nonneg_left hm (mul_nonneg hU hz.le)).trans_eq (by unfold whiteCost; ring)

/-- Here u is the pointwise precision and W the cardinality of the
omitted panel. F contains the fixed prediction constant. -/
theorem Level.fisher (t : Level ν α C N (step J) r x)
    (s : Stop α J (Q ν r N) (D ν r N) f) (hx : x ≤ f * step J)
    (he : (R:ℝ)/r = N) (hk : 1 ≤ K) (hr : K * N^(sigma α (step J)) ≤ r)
    {u W M F : ℝ} (hU : 0 ≤ U) (hM : 0 ≤ M) (hF : 0 ≤ F) (hu : 0 ≤ u)
    (hz : u ≤ U * whitePrice ν α R r) (hw : W ≤ M * ((r:ℝ)*N^(x+step J))^3)
    (hc : U * C * allowance α C K N ≤ 1) :
    let i := nearRadius r N α (step J) K x
    u ≤ 1 / boxSum ν i ∧
    W * u * (F * (boxSum ν i / ((i:ℝ)+1)^3)) ≤
      M * U * F * C * whiteCost ν R r N α (step J) K x := by
  let i := nearRadius r N α (step J) K x
  have hC := t.growth.constant_pos
  have hp := boxSum_pos t.growth.free i
  have hn := t.pos
  constructor
  · rw [le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_right hz hp.le).trans ((t.local_price hk hr he hU).trans
      ((mul_le_mul_of_nonneg_left (t.discounted s hx he hk hr).1
        (mul_nonneg hU hC.le)).trans hc))
  · have hi : 1 ≤ i := (t.near hk hr t.start).1
    have hy := mul_le_mul hw hz hu (by positivity)
    have hy' := mul_le_mul_of_nonneg_left (t.growth.local_volume hi) hF
    exact (mul_le_mul hy hy' (by positivity) ((mul_nonneg (by positivity : 0 ≤ M *
      ((r:ℝ)*N^(x+step J))^3) (hu.trans hz)))).trans_eq (by unfold i whiteCost; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
