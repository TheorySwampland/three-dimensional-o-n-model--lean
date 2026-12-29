module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Cell.Separation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Spin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Old answers are read in centered boxes whose radius is limited by
the current child level and by one eighth of the nearest center distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset StatisticalMechanics
open Equator.Window
open Equator.Window.Ramp.Budget.Plan.Scale

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {i : ℕ}
    {S : Finset (Site × ℕ)} {p q : Site × ℕ}

def freshSizes (i : ℕ) (S : Finset (Site × ℕ)) (p : Site × ℕ) :=
  insert (radius t.r N (t.height i-t.σ)) ((S.erase p).image fun q => Prediction.gap p.1 q.1 / 8)

def freshRadius (i : ℕ) (S : Finset (Site × ℕ)) (p : Site × ℕ) :=
  (freshSizes t i S p).min' (insert_nonempty _ _)

theorem freshRadius_le_boundary : t.freshRadius i S p ≤ radius t.r N (t.height i-t.σ) :=
  min'_le _ _ (mem_insert_self _ _)

theorem freshRadius_le_neighbor (hq : q ∈ S.erase p) :
    t.freshRadius i S p ≤ Prediction.gap p.1 q.1 / 8 :=
  min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ hq))

theorem freshRadius_cases (i : ℕ) (S : Finset (Site × ℕ)) (p : Site × ℕ) :
    t.freshRadius i S p = radius t.r N (t.height i-t.σ) ∨
      ∃ q ∈ S.erase p, t.freshRadius i S p = Prediction.gap p.1 q.1 / 8 := by
  rcases mem_insert.mp ((freshSizes t i S p).min'_mem (insert_nonempty _ _)) with hb | h
  · exact .inl hb
  obtain ⟨q,hq,he⟩ := mem_image.mp h
  exact .inr ⟨q,hq,he.symm⟩

private theorem reserve_eight : 8 ≤ N^t.σ := by
  have hj : (1:ℝ) ≤ t.J := by exact_mod_cast t.stop.positive.trans_le t.stop.index
  refine (show (8:ℝ) ≤ 16464 * t.J by linarith only [hj]).trans
    (t.clearance.trans (Real.rpow_le_rpow_of_exponent_le t.size.one ?_))
  unfold σ
  linarith only [t.resolution.reserve]

theorem length_pos (u : ℕ) : 1 ≤ t.length u :=
  radius_pos t.resolution.inner t.size.one
    (add_nonneg (t.height_nonneg u) t.resolution.reserve.le)

private theorem length_clearance {u v : ℕ} (huv : u < v) :
    8 * (t.length u : ℝ) ≤ (t.r:ℝ) * N^(t.height v-t.σ) := by
  have hv := t.height_mono (show u+1 ≤ v by omega)
  rw [t.height_succ] at hv
  have hs : t.height u + t.σ + t.σ ≤ t.height v-t.σ := by
    unfold σ
    linarith only [hv, t.resolution.narrow, t.resolution.reserve]
  have ha := Real.rpow_le_rpow_of_exponent_le t.size.one hs
  rw [Real.rpow_add t.size.base] at ha
  have hl : (t.length u:ℝ) ≤ (t.r:ℝ)*N^(t.height u+t.σ) :=
    (radius_bound t.resolution.inner t.size.one
      (add_nonneg (t.height_nonneg u) t.resolution.reserve.le)).2
  calc
    _ ≤ 8 * ((t.r:ℝ) * N^(t.height u+t.σ)) := mul_le_mul_of_nonneg_left hl (by norm_num)
    _ = (t.r:ℝ) * (N^(t.height u+t.σ) * 8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left t.reserve_eight (Real.rpow_nonneg t.size.base.le _)).trans ha)
      (Nat.cast_nonneg _)

theorem trial_le_freshRadius (hp : p.2 < i)
    (hpair : ∀ q ∈ S.erase p,
      2 * ((t.r:ℝ)*N^(t.height (max p.2 q.2+1)-t.σ)) < dist p.1 q.1) :
    2 * t.length p.2 ≤ t.freshRadius i S p := by
  refine (le_min'_iff _ _).mpr fun s hs => ?_
  rcases mem_insert.mp hs with rfl | hs
  · apply Nat.le_floor
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 8) (Nat.cast_nonneg _)).trans
      (t.length_clearance hp)
  · obtain ⟨q,hq,rfl⟩ := mem_image.mp hs
    apply (Nat.le_div_iff_mul_le (by decide : 0 < (8:ℕ))).mpr
    have h := t.length_clearance (show p.2 < max p.2 q.2+1 by omega)
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, Prediction.gap_cast, dist_comm]
    linarith only [h, hpair q hq]

theorem freshRadius_le_row (hi : i ≤ t.f) : t.freshRadius i S p ≤ R := by
  refine (t.freshRadius_le_boundary).trans ((radius_mono _ t.size.one ?_).trans t.resolution.cap)
  have h := (t.height_mono hi).trans t.stop.unit
  unfold σ
  linarith only [h, t.resolution.reserve]

theorem freshRadius_real_boundary :
    (t.freshRadius i S p : ℝ) ≤ (t.r:ℝ)*N^(t.height i-t.σ) :=
  (Nat.cast_le.mpr t.freshRadius_le_boundary).trans (Nat.floor_le (by
    have := t.size.base
    positivity))

theorem freshRadius_real_neighbor (hq : q ∈ S.erase p) :
    (t.freshRadius i S p : ℝ) ≤ dist p.1 q.1 / 8 := by
  have h := (Nat.mul_le_mul_right 8 (t.freshRadius_le_neighbor (i := i) hq)).trans
    (Nat.div_mul_le_self (Prediction.gap p.1 q.1) 8)
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mpr
  have h' : ((t.freshRadius i S p * 8 : ℕ) : ℝ) ≤ Prediction.gap p.1 q.1 :=
    Nat.cast_le.mpr h
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Prediction.gap_cast, dist_comm] using h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
