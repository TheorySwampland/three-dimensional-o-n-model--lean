module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Cover
public import ONModel3D.StatisticalMechanics.Cylinder.Band.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On comparable rectangles a dyadic mesh at a fixed fraction
of the width has uniformly bounded central cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal

open Filter
open QFTModel.ONModel3D.StatisticalMechanics.Cylinder
open scoped Topology

def coverDepth (R : ℕ+) : ℕ := Nat.log 2 (R.val/16)

def coverRadius (R : ℕ+) : ℕ := 2 ^ coverDepth R

theorem scale_bounds {R : ℕ+} (hR : 16 ≤ R.val) : 16 * coverRadius R ≤ R.val ∧ R.val < 32 * coverRadius R := by
  have hp : R.val / 16 ≠ 0 := by omega
  have hlo : coverRadius R ≤ R.val / 16 := Nat.pow_log_le_self 2 hp
  have hhi : R.val / 16 < 2 ^ (coverDepth R + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have h₁ := (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mp hlo
  have h₂ := (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mp hhi
  rw [pow_succ,← coverRadius] at h₂
  exact ⟨by omega,by omega⟩

theorem eventually_scale_bounds : ∀ᶠ R in Shape.widths,
    16 * coverRadius R ≤ R.val ∧ R.val < 32 * coverRadius R := by
  filter_upwards [Band.width_limit.eventually (eventually_ge_atTop (16:ℝ))] with R hR
  exact scale_bounds (by exact_mod_cast hR)

theorem cover_area_le {R : ℕ+} (hR : R.val < 32 * coverRadius R) {W H : ℕ}
    {C : ℝ} (hC : 0 ≤ C) (hW : (W:ℝ) ≤ C * R.val) (hH : (H:ℝ) ≤ C * R.val) :
    (W:ℝ) * H / (coverRadius R : ℝ)^2 ≤ (32*C)^2 := by
  have hL : 0 < (coverRadius R : ℝ) := Nat.cast_pos.mpr (pow_pos (by decide) _)
  have h' : (R.val:ℝ) ≤ 32 * (coverRadius R : ℝ) := by exact_mod_cast hR.le
  have hmul : C * (R.val:ℝ) ≤ (32*C) * (coverRadius R : ℝ) := by
    calc
      _ ≤ C * (32 * (coverRadius R : ℝ)) := mul_le_mul_of_nonneg_left h' hC
      _ = _ := by ring
  have hw := (div_le_iff₀ hL).mpr (hW.trans hmul)
  have hh := (div_le_iff₀ hL).mpr (hH.trans hmul)
  rw [pow_two,← div_mul_div_comm,pow_two]
  exact mul_le_mul hw hh (div_nonneg (Nat.cast_nonneg _) hL.le) (mul_nonneg (by norm_num) hC)

private theorem coverDepth_le_log {R : ℕ+} (hR : 16 * coverRadius R ≤ R.val) :
    (coverDepth R : ℝ) ≤ Real.log (R.val : ℝ) / Real.log 2 := by
  have hle : coverRadius R ≤ R.val := by omega
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
  rw [← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast hle

private theorem eventually_depth_cost {A : ℝ} (hA : 0 ≤ A) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in Shape.widths, A*(coverDepth R : ℝ) + B ≤ ε * R.val := by
  have hlog := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Band.width_limit).const_mul
    (A / Real.log 2)
  have hinv := (tendsto_inv_atTop_zero.comp Band.width_limit).const_mul B
  have hsum := hlog.add hinv
  rw [mul_zero,mul_zero,zero_add] at hsum
  filter_upwards [eventually_scale_bounds,hsum.eventually_lt_const hε] with R hR he
  apply (div_le_iff₀ (Nat.cast_pos.mpr R.pos)).mp
  calc
    _ ≤ (A*(Real.log (R.val:ℝ)/Real.log 2) + B) / R.val :=
      div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left (coverDepth_le_log hR.1) hA) le_rfl)
        (Nat.cast_nonneg _)
    _ = (A / Real.log 2) * (Real.log (R.val:ℝ) / R.val) + B * ((R.val:ℝ)⁻¹) := by ring
    _ ≤ _ := he.le

theorem vertical_cover_surgery {C K ε : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ R in Shape.widths, ∀ W H : ℕ, R.val ≤ W → R.val ≤ H →
      (W:ℝ) ≤ C*R.val → (H:ℝ) ≤ C*R.val →
      ∃ ps : Finset (Piece W H), (∀ x < W, ∀ y < H, ∃ p ∈ ps, p.Covers (x,y)) ∧
        (∀ p ∈ ps, p.r ≤ coverRadius R ∧ p.Vertical) ∧
        (ps.card:ℝ)*K ≤ 4096*K*H + ε*R.val := by
  let B := 4096*K*((32*C)^2 + 1)
  filter_upwards [eventually_scale_bounds,eventually_depth_cost (A := 0) le_rfl B hε] with R hR hsmall
  intro W H _ hH hW' hH'
  obtain ⟨ps,hps,hvalid,hcard⟩ := vertical_cover W H (coverDepth R) (hR.1.trans hH)
  refine ⟨ps,hps,hvalid,?_⟩
  have harea := cover_area_le hR.2 hC hW' hH'
  have hB : B ≤ ε*(R.val:ℝ) := by simpa only [zero_mul,zero_add] using hsmall
  calc
    _ ≤ (4096*((H:ℝ) + (W:ℝ)*H/(coverRadius R : ℝ)^2 + 1))*K := mul_le_mul_of_nonneg_right hcard hK
    _ ≤ (4096*((H:ℝ) + (32*C)^2 + 1))*K := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add le_rfl harea) le_rfl) (by norm_num)) hK
    _ = 4096*K*H + B := by unfold B; ring
    _ ≤ _ := add_le_add le_rfl hB

theorem temporal_cover_surgery {C K ε : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ R in Shape.widths, ∀ W H : ℕ, R.val ≤ W → R.val ≤ H →
      (W:ℝ) ≤ C*R.val → (H:ℝ) ≤ C*R.val →
      ∃ ps : Finset (Piece W H), (∀ x < W, ∀ y < H, ∃ p ∈ ps, p.Covers (x,y)) ∧
        (∀ p ∈ ps, p.r ≤ coverRadius R ∧ p.Temporal) ∧ (ps.card:ℝ)*K ≤ ε*R.val := by
  let B := 4096*K*((32*C)^2 + 1)
  filter_upwards [eventually_scale_bounds,eventually_depth_cost (A := 4096*K) (by positivity) B hε] with R hR hsmall
  intro W H hW hH hW' hH'
  obtain ⟨ps,hps,hvalid,hcard⟩ := temporal_cover W H (coverDepth R) (hR.1.trans hW) (hR.1.trans hH)
  refine ⟨ps,hps,hvalid,?_⟩
  have harea := cover_area_le hR.2 hC hW' hH'
  calc
    _ ≤ (4096*((coverDepth R:ℝ) + (W:ℝ)*H/(coverRadius R : ℝ)^2 + 1))*K := mul_le_mul_of_nonneg_right hcard hK
    _ ≤ (4096*((coverDepth R:ℝ) + (32*C)^2 + 1))*K := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add le_rfl harea) le_rfl) (by norm_num)) hK
    _ = 4096*K*(coverDepth R:ℝ) + B := by unfold B; ring
    _ ≤ _ := hsmall

theorem vertical_cover_scaled {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ R in Shape.widths, ∀ W H : ℕ, R.val ≤ W → R.val ≤ H →
      (W:ℝ) ≤ C*R.val → (H:ℝ) ≤ C*R.val →
      ∃ ps : Finset (Piece W H), (∀ x < W, ∀ y < H, ∃ p ∈ ps, p.Covers (x,y)) ∧
        (∀ p ∈ ps, p.r ≤ coverRadius R ∧ p.Vertical) ∧ (ps.card:ℝ) ≤ 4096*H + ε*R.val := by
  simpa only [mul_one] using vertical_cover_surgery (K := 1) hC zero_le_one hε

theorem temporal_cover_scaled {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ R in Shape.widths, ∀ W H : ℕ, R.val ≤ W → R.val ≤ H →
      (W:ℝ) ≤ C*R.val → (H:ℝ) ≤ C*R.val →
      ∃ ps : Finset (Piece W H), (∀ x < W, ∀ y < H, ∃ p ∈ ps, p.Covers (x,y)) ∧
        (∀ p ∈ ps, p.r ≤ coverRadius R ∧ p.Temporal) ∧ (ps.card:ℝ) ≤ ε*R.val := by
  simpa only [mul_one] using temporal_cover_surgery (K := 1) hC zero_le_one hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal
end
