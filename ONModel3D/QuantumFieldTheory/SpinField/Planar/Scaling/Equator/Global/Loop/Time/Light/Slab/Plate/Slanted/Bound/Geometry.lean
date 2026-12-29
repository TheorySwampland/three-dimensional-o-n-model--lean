module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Slanted.Bound.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Site
import Mathlib.Data.Int.Basic

/-! # Address comparison and the empty interval in the two unfolded strips -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate.Slanted

open UniqueCFT.Entropy

variable {n h R k : ℕ} {T b : ℕ+}

private theorem int_eq_of_cast_eq {m : ℕ} {u v : ℤ} (hd : |u-v| < (m:ℤ))
    (he : (u : ZMod m) = (v : ZMod m)) : u = v := by
  have hv := (ZMod.intCast_eq_intCast_iff_dvd_sub v u m).mp he.symm
  have h : (u-v).natAbs < ((m:ℤ).natAbs) := by
    rw [Int.natAbs_natCast, ← Nat.cast_lt (α := ℤ), Int.natCast_natAbs]
    exact hd
  exact Int.eq_of_sub_eq_zero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv h)

private theorem offset_range (E : Slanted n) (T : ℕ+) :
    0 ≤ E.offset T ∧ E.offset T ≤ T.val := by
  cases he : E.late <;> simp [offset, he]

theorem forwardPose_first (E : Slanted n) (T : ℕ+) (h R k : ℕ) (z : Sweep.Site) :
    (E.forwardPose T h R k).atSite z 0 =
      E.pose.atSite z 0 + (2*(k:ℤ)*h-E.offset T-E.lag-3*R) := by
  simp [forwardPose, Pose.atSite_move]

theorem forwardPose_second (E : Slanted n) (T : ℕ+) (h R k : ℕ) (z : Sweep.Site) :
    (E.forwardPose T h R k).atSite z 1 = E.pose.atSite z 1 := by
  simp [forwardPose, Pose.atSite_move]

/-- A shared reduced site at a common forward cut fixes the center and the original address. -/
theorem forward_address {E E' : Slanted n} (hT : 2*h ≤ T.val) {z z' : Sweep.Site}
    (hz : 8*(R:ℤ) ≤ E.pose.atSite z 0 ∧ E.pose.atSite z 0 ≤ (h:ℤ)-8*R)
    (hz' : 8*(R:ℤ) ≤ E'.pose.atSite z' 0 ∧ E'.pose.atSite z' 0 ≤ (h:ℤ)-8*R)
    (hl : E.lag = E'.lag)
    (he : (E.forwardPose T h R k).reduce (wide T) b z =
      (E'.forwardPose T h R k).reduce (wide T) b z') :
    E.late = E'.late ∧ E.address b z = E'.address b z' := by
  rw [Pose.reduce_apply, Pose.reduce_apply, forwardPose_first, forwardPose_first,
    forwardPose_second, forwardPose_second] at he
  have hu := offset_range E T
  have hv := offset_range E' T
  have hT' : 2*(h:ℤ) ≤ T.val := by exact_mod_cast hT
  have hT₀ : (0:ℤ) < T.val := by exact_mod_cast T.pos
  have hw : ((wide T).val:ℤ) = 2*(T.val:ℤ) := by
    change ((2*T.val:ℕ):ℤ) = _
    exact Nat.cast_mul 2 T.val
  have hfirst := int_eq_of_cast_eq (m := (wide T).val)
    (by rw [hw, abs_lt]; omega) (congrArg Prod.fst he)
  have hlate : E.late = E'.late := by
    cases hE : E.late <;> cases hE' : E'.late
    · rfl
    · simp [offset, hE, hE'] at hfirst
      omega
    · simp [offset, hE, hE'] at hfirst
      omega
    · rfl
  have hcoord : E.pose.atSite z 0 = E'.pose.atSite z' 0 := by
    have heq : E.offset T = E'.offset T := by simp [offset, hlate]
    omega
  refine ⟨hlate, Prod.ext hcoord ?_⟩
  change (E.pose.atSite z 1 : ZMod b.val) = (E'.pose.atSite z' 1 : ZMod b.val)
  exact congrArg (fun p : Flat.Section (wide T) b => p.2) he

theorem backwardPose_first (E : Slanted n) (h R : ℕ) (z : Sweep.Site) :
    (E.backwardPose h R).atSite z 0 = -(E.pose.atSite z 0) + (h+E.lag-4*R) := by
  simp [backwardPose, Pose.atSite_move, Pose.atSite_mirrorX]

theorem backwardPose_second (E : Slanted n) (h R : ℕ) (z : Sweep.Site) :
    (E.backwardPose h R).atSite z 1 = E.pose.atSite z 1 := by
  simp [backwardPose, Pose.atSite_move, Pose.atSite_mirrorX]

/-- The long strip leaves a margin on each side of the reflected probe. -/
theorem backward_inside {E : Slanted n} (hr : 2 ≤ R) (hh : 32*R ≤ h) {z : Sweep.Site}
    (hz : 8*(R:ℤ) ≤ E.pose.atSite z 0 ∧ E.pose.atSite z 0 ≤ (h:ℤ)-8*R)
    (hl : |E.lag| ≤ 2*(R:ℤ)) :
    2 ≤ (E.backwardPose h R).atSite z 0 ∧
      (E.backwardPose h R).atSite z 0 ≤ ((h-8*R:ℕ):ℤ)-2 := by
  have hl' := abs_le.mp hl
  have hw : ((h-8*R:ℕ):ℤ) = (h:ℤ)-8*R := by
    rw [Nat.cast_sub (by omega : 8*R ≤ h), Nat.cast_mul, Nat.cast_ofNat]
  rw [backwardPose_first, hw]
  omega

/-- Equality at a backward cut determines both the center and the lag. -/
theorem backward_cut_info {E E' : Slanted n} (hr : 2 ≤ R) (hh : 32*R ≤ h) (hT : 2*h ≤ T.val)
    (hl : |E.lag| ≤ 2*(R:ℤ)) (hl' : |E'.lag| ≤ 2*(R:ℤ))
    (he : E.backwardCut T h R k = E'.backwardCut T h R k) :
    E.late = E'.late ∧ E.lag = E'.lag := by
  have hu := offset_range E T
  have hv := offset_range E' T
  have h₁ := abs_le.mp hl
  have h₂ := abs_le.mp hl'
  have hw : ((wide T).val:ℤ) = 2*(T.val:ℤ) := by
    change ((2*T.val:ℕ):ℤ) = _
    exact Nat.cast_mul 2 T.val
  unfold backwardCut at he
  have hfirst := int_eq_of_cast_eq (m := (wide T).val)
    (by rw [hw, abs_lt]; omega) he
  have hlate : E.late = E'.late := by
    cases hE : E.late <;> cases hE' : E'.late
    · rfl
    · simp [offset, hE, hE'] at hfirst
      omega
    · simp [offset, hE, hE'] at hfirst
      omega
    · rfl
  have heq : E.offset T = E'.offset T := by simp [offset, hlate]
  exact ⟨hlate, by omega⟩

/-- The reflected address reduces injectively on the interior of the long strip. -/
theorem backward_address {E E' : Slanted n} (hh : 0 < h-8*R) {z z' : Sweep.Site}
    (hz : 2 ≤ (E.backwardPose h R).atSite z 0 ∧
      (E.backwardPose h R).atSite z 0 ≤ ((h-8*R:ℕ):ℤ)-2)
    (hz' : 2 ≤ (E'.backwardPose h R).atSite z' 0 ∧
      (E'.backwardPose h R).atSite z' 0 ≤ ((h-8*R:ℕ):ℤ)-2)
    (hl : E.lag = E'.lag)
    (he : (E.backwardPose h R).reduce (Transverse.height (h-8*R) hh) b z =
      (E'.backwardPose h R).reduce (Transverse.height (h-8*R) hh) b z') :
    E.address b z = E'.address b z' := by
  rw [Pose.reduce_apply, Pose.reduce_apply] at he
  have hfirst := int_eq_of_cast_eq (m := (Transverse.height (h-8*R) hh).val)
    (by change |(E.backwardPose h R).atSite z 0-(E'.backwardPose h R).atSite z' 0| <
          ((2*(h-8*R):ℕ):ℤ)
        rw [abs_lt]
        omega) (congrArg Prod.fst he)
  rw [backwardPose_first, backwardPose_first] at hfirst
  refine Prod.ext (by dsimp [address]; omega) ?_
  have hsecond := congrArg (fun p : Flat.Section (Transverse.height (h-8*R) hh) b => p.2) he
  simpa only [address, backwardPose_second] using hsecond

/-- No backward cut meets the interval immediately after the reflected center. -/
theorem backward_avoid {E : Slanted n} (_hr : 2 ≤ R) (hh : 32*R ≤ h) (hT : 2*h ≤ T.val)
    (hl : |E.lag| ≤ 2*(R:ℤ)) {t : ℕ} (ht : t < R) :
    E.backwardCut T h R k ≠ ((((2*(k:ℤ)+1)*h + 8*R:ℤ)) : ZMod (wide T).val) + t := by
  intro he
  have hu := offset_range E T
  have hl' := abs_le.mp hl
  have hw : ((wide T).val:ℤ) = 2*(T.val:ℤ) := by
    change ((2*T.val:ℕ):ℤ) = _
    exact Nat.cast_mul 2 T.val
  rw [← Int.cast_natCast (R := ZMod (wide T).val) t, ← Int.cast_add] at he
  unfold backwardCut at he
  have hfirst := int_eq_of_cast_eq (m := (wide T).val)
    (by rw [hw, abs_lt]; omega) he
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate.Slanted
end
