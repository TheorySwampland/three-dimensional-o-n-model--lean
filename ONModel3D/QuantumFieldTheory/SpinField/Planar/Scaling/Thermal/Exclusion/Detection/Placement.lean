module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Series

/-! All lattice margins in the elementary bands, including both
integer roundings and the inner and outer supporting walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Sample labels edge label_eq connected_mono signed record)
open Colour (Leg)
open Wall (Geometry active scale)
open XY.Current (internalBonds mem_internal)
open NonGaussian.Charge.Tail (radius)
open NonGaussian.NearLeg (cast_radius)

open Stress.Fixed.Gap

variable {R G m B K n : ℕ} {p : Wall.Pair} {e : Bool}

private theorem stop_upper (hg : Geometry p B K n) (e side : Bool) :
    stop B K n e side ≤ B * scale B K e * n + 1 := by
  cases side
  · have hb : (1 : ℝ) ≤ B := by exact_mod_cast (by have := hg.collar; omega : 1 ≤ B)
    have ht : 0 ≤ scale B K e := by
      cases e
      · exact (Ring.inner_pos hg.collar hg.size).le
      · exact zero_le_one
    have H := mul_nonneg ht (Nat.cast_nonneg (α := ℝ) n)
    change scale B K e * n / 2 ≤ _
    linarith only [H,le_mul_of_one_le_left H hb]
  · change B * scale B K e * n - 2 ≤ B * scale B K e * n + 1
    linarith

theorem fits (hg : Geometry p B K n) (hR : 64*64 ≤ R) (hG : 1 ≤ G)
    (hw : 4 * width R G m ≤ B) (hn : 3 ≤ scale B K e * n / B) :
    Fits B K n e (rings R G B K n e) m := by
  intro side j hj
  have hb := hg.collar
  have hr : 1 ≤ R := by omega
  let q := rings R G B K n e side
  obtain ⟨hs,hu⟩ := initial_low (by omega) hn side
  have hlo : start B K n e side ≤ q.t j :=
    hu.trans (Nat.cast_le.mpr (lower hr hG _ _))
  have hhi : (q.L j : ℝ) ≤ stop B K n e side := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (upper hr hG (initial B K n e side) hj)
    rw [Nat.cast_mul] at h
    exact h.trans (initial_high hb hw hn side)
  have hpos : (1 : ℝ) ≤ q.t j := by linarith only [hs,hn,hlo]
  have hpos' : 1 ≤ q.t j := by exact_mod_cast hpos
  refine ⟨hpos',?_,?_,?_,hhi⟩
  · change 64 * (64 * q.t j) ≤ R * q.t j
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hR
  · intro x hx
    change x ∈ Arm.window (q.t j) (q.L j) at hx
    obtain ⟨hh,hm⟩ := Finset.mem_sdiff.mp hx
    have ht := not_le.mp (mt Critical.mem_box_norm.mpr hm)
    rw [Nat.cast_mul, Nat.cast_ofNat] at ht
    rw [Wall.mem_active hg.size hg.fits]
    exact ⟨by linarith only [hs,ht,hlo,hpos],
      (Critical.mem_box_norm.mp hh).trans (hhi.trans (stop_upper hg e side))⟩
  · change start B K n e side ≤ (↑(64*q.t j : ℕ) : ℝ)
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hlo,hpos]

theorem scale_large (hB : 8 < B) (hK : 256 ≤ K) (e : Bool) :
    Tendsto (fun n : ℕ => scale B K e * n / B) atTop atTop := by
  have ht : 0 < scale B K e := by
    cases e
    · exact Ring.inner_pos hB hK
    · exact zero_lt_one
  have hb : (0 : ℝ) < B := by positivity
  simpa only [div_mul_eq_mul_div] using
    tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos ht hb)

theorem large_rings (hB : 8 < B) (hK : 256 ≤ K) (e : Bool)
    (hR : 1 ≤ R) (hG : 1 ≤ G) (T : ℕ) :
    ∀ᶠ n : ℕ in atTop, 3 ≤ scale B K e * n / B ∧
      ∀ side j, T ≤ (rings R G B K n e side).t j := by
  filter_upwards [(scale_large hB hK e).eventually_ge_atTop 3,
    (scale_large hB hK e).eventually_ge_atTop T] with n hn hT
  refine ⟨hn,fun side j => ?_⟩
  have h := initial_low (by omega) hn side
  exact (Nat.cast_le.mp (hT.trans (h.1.trans h.2))).trans (lower hR hG _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
