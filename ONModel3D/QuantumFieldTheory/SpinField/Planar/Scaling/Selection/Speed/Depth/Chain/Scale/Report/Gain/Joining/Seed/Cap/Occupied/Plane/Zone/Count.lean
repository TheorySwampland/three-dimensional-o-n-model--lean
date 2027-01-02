module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Zone.Patch
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The number of blocked cells grows at most cubically in the scaled physical radius, uniformly in the pole and the spherical grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network.Flow
open QFTInfra.Foundation (Point)

variable {κ : Type}

theorem pole_count (F : Frame κ) (U : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ {c : Point 2} {r : ℝ} (v : Lens.View F c r), ∀ n > 0,
      ((poleSet v U n).card:ℝ) ≤ C * (1+r*n)^3 := by
  let L := max 0 (Lens.depth F U)
  obtain ⟨C,hC,h⟩ := patch_count (L+24)
  refine ⟨C,hC,?_⟩
  intro c r v n hn
  let b := ⌊r*n⌋₊+1
  have hb : 0 < b := Nat.succ_pos _
  have hr : r < 1 := v.small.trans_lt ((Lens.margin_le F).trans_lt (by norm_num))
  have hz : 0 ≤ r*n := mul_nonneg v.pos.le (Nat.cast_nonneg _)
  have hbn : b ≤ n := (Nat.floor_lt hz).mpr
    ((mul_lt_mul_of_pos_right hr (Nat.cast_pos.mpr hn)).trans_eq (one_mul _))
  have hb' : (b:ℝ) ≤ 1+r*n := by
    rw [show b = ⌊r*n⌋₊+1 from rfl,Nat.cast_add,Nat.cast_one,add_comm]
    exact add_le_add le_rfl (Nat.floor_le hz)
  let q := n/b
  have hq : r*(q:ℝ) ≤ 1 := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hb : (0:ℝ) < b)
    rw [one_mul,mul_assoc,← Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_mul_le_self n b)) v.pos.le).trans ?_
    simpa only [b,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (r*n)).le
  have hs : (Lens.depth F U*r + 24*(1/(n:ℝ)))*(q:ℝ) ≤ L+24 := by
    rw [add_mul,mul_assoc,mul_one_div]
    refine add_le_add ?_ ?_
    · have hp := mul_nonneg v.pos.le (Nat.cast_nonneg (α := ℝ) q)
      exact (mul_le_mul_of_nonneg_right (le_max_right 0 _) hp).trans
        (mul_le_of_le_one_right (le_max_left ..) hq)
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_self n b)) (by norm_num))
  exact (h n b hb hbn (-v.axis) _ hs).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hb' 3) (zero_le_one.trans hC))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
