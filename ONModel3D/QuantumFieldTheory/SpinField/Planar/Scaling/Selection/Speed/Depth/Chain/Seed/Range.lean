module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Common

/-! A fixed forward offset of the restart segment stays inside every
eventual local condition at the common depth. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Asymptotics Filter
open Meet.Weight (actual)

variable {l : Filter ℕ} {w D : ℕ → ℝ}

private theorem one_le_actual (hw : Meet.PositiveScale l w) (hc : Common l w D) :
    ∀ᶠ n in l, 1 ≤ actual w D n := by
  obtain ⟨h₁, h₂, _⟩ := Meet.Weight.separation hw hc.nonneg hc.room
  filter_upwards [hw.large, (h₁.trans h₂).bound one_pos] with n hn hb
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul, Real.norm_eq_abs] at hb
  exact Nat.one_le_cast.mp (hn.trans ((le_abs_self _).trans hb))

private theorem range_dist {n j k i : ℕ} (hk : 1 ≤ k) (hl : n+j-k ≤ i) (hu : i ≤ n+j) :
    Nat.dist n i ≤ (j+1)*k := by
  have hj := Nat.mul_le_mul_left j hk
  rw [mul_one] at hj
  rw [Nat.add_mul, one_mul]
  unfold Nat.dist
  omega

theorem segment {P : ℕ → Prop} (hw : Meet.PositiveScale l w) (hc : Common l w D)
    (ha : ∀ᶠ n in l, P n) (j : ℕ) : ∀ᶠ n in l,
      let k := actual w D n
      k ≤ n ∧ ∀ i, n+j-k ≤ i → i ≤ n+j → P i := by
  filter_upwards [hc.contains hw ha (j+1 : ℕ), one_le_actual hw hc] with n hn hk
  have hb : (j+1)*actual w D n < reach P n := (Nat.cast_lt (α := ℝ)).mp (by
    rw [Nat.cast_mul]
    exact hn)
  have hle : actual w D n ≤ (j+1)*actual w D n := by
    simpa only [one_mul] using Nat.mul_le_mul_right (actual w D n) (show 1 ≤ j+1 from Nat.succ_pos j)
  exact ⟨hle.trans (hb.le.trans (reach_le_index _ _)),
    fun i hi hj => inside ((range_dist hk hi hj).trans_lt hb)⟩

theorem lag (hw : Meet.PositiveScale l w) (hc : Common l w D) (j : ℕ) :
    Tendsto (fun n => n+j-actual w D n) l l := by
  apply hc.moves hw (L := (j+1 : ℕ))
  filter_upwards [one_le_actual hw hc] with n hk
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr (range_dist hk le_rfl (Nat.sub_le _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
end
