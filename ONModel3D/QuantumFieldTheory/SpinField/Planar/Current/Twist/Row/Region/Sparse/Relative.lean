module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Charge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment.Diagonal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Shell
import Mathlib.Tactic.FieldSimp

/-! Uniform comparison of the two measured axial ratios on ordinary
records. At each fixed gap only bounded end intervals can be missed.
The comparison constant is fixed before the gap is chosen. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Long.Profile (Selected)
open IntegerCharge.Growth.History (count)
open Scaling.Thermal
open Scaling.Thermal.Length (X g)
open Scaling.Thermal.Length.Marked (Wide)
open Scaling.Collision.Fusion (A B)
open Critical (pointDecayConstant pointDecayConstant_pos)
open scoped Classical

variable {l : ℕ} {δ a α ρ C c : ℝ}

theorem rare_of_margins (ha : 0 < a) {E : Set ℕ} {L M : ℕ}
    (h : ∀ᶠ s : ℕ in atTop, Record l s δ → ∀ v ∈ E, L ≤ v → v + M ≤ Nat.log 2 s →
      (↑(Nat.log 2 s - v : ℕ):ℝ) ≤ a * (Nat.log 2 s:ℝ) → False) :
    Rare l δ a E := by
  intro ζ hζ
  have ht := (Segment.span_top ha).const_mul_atTop hζ
  filter_upwards [h, ht.eventually_ge_atTop ((↑(L+M : ℕ)):ℝ)] with s hs he hr
  let n := Nat.log 2 s
  let N := ⌊a * (n:ℝ)⌋₊
  have hc : count E (n-N) n ≤ L+M := by
    have hu : ((Finset.Ico (n-N) n).filter (· ∈ E)) ⊆
        Finset.range L ∪ Finset.Ico (n-M) n := by
      intro v hv
      obtain ⟨hi, hv⟩ := Finset.mem_filter.mp hv
      obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hi
      by_cases hL : v < L
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hL)
      by_cases hM : v + M ≤ n
      · have hN : n-v ≤ N := by omega
        exact (hs hr v hv (le_of_not_gt hL) hM
          ((Nat.cast_le.mpr hN).trans (Nat.floor_le (by positivity)))).elim
      exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, h₂⟩)
    refine (Finset.card_le_card hu).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_range, Nat.card_Ico]
    omega
  exact (Nat.cast_le.mpr hc).trans he

private theorem normalize {β : Length.Band} {i j : ℕ} (hc : 0 < c)
    (hi : c * A (XY.freeState β) (2^i) ≤ g β i) (hC : 1 ≤ C)
    (hw : Wide α ρ C β i j) :
    Length.relative β i ≤ (pointDecayConstant * C / c) * Length.relative β j := by
  have hν := Length.Return.Active.band β
  have hp := pointDecayConstant_pos
  have hC' := zero_lt_one.trans_le hC
  have h₁ := hν.amplitude_pos (2^i)
  have h₂ := hν.amplitude_pos (2^j)
  have hg (k : ℕ) : 0 < g β k := free_axial_pos (Length.in_band β.property).1 _
  have hj : g β j ≤ pointDecayConstant * A (XY.freeState β) (2^j) :=
    Scaling.Record.Axis.regular_upper hν.regular (one_le_pow₀ one_le_two)
  let ν := XY.freeState (β:ℝ)
  rw [Length.relative, Length.relative, ← mul_div_assoc, div_le_div_iff₀ (hg i) (hg j)]
  calc
    _ ≤ B ν (2^i) * (pointDecayConstant * A ν (2^j)) :=
      mul_le_mul_of_nonneg_left hj h₁.le
    _ = pointDecayConstant * (A ν (2^j) * B ν (2^i)) := by ring
    _ ≤ pointDecayConstant * (C * (A ν (2^i) * B ν (2^j))) :=
      mul_le_mul_of_nonneg_left hw.ratio hp.le
    _ = pointDecayConstant * C / c * B ν (2^j) * (c * A ν (2^i)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hi
      (mul_nonneg (by positivity) h₂.le)

private theorem at_selected (hα : 0 < α) {i : ℕ}
    (hi : Selected (XY.freeState betaChi) α i) :
    Charge.Regular (X betaChi) (1+α) ((2:ℝ)^(1+α)) (2^i) := by
  rw [Selected, Threshold.boxSum_eq] at hi
  exact Length.Marked.Series.base (β := critical) (p := 1+α) (i := i) (by positivity) hi

set_option maxHeartbeats 480000 in
theorem relative (ha : 0 < a) (hα : 0 < α) (hC : 1 ≤ C)
    (h : Compared l δ a α ((2:ℝ)^(1+α)) ρ C) :
    ∃ K > (0:ℝ), ∀ d : ℕ, 10 ≤ d → Rare l δ a
      {v | Selected (XY.freeState betaChi) α v ∧ Selected (XY.freeState betaChi) α (v-d) ∧
        ¬ (Length.relative betaChi (v-d) ≤ K * Length.relative betaChi v)} := by
  have hp := pointDecayConstant_pos
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨c, hc, hu⟩ := Length.Marked.Transfer.axial (B := (2:ℝ)^(1+α)) hα (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  refine ⟨pointDecayConstant * C / c, by positivity, fun d hd => ?_⟩
  obtain ⟨L, hL⟩ := h d hd
  refine rare_of_margins (L := max N L + d) (M := L) ha ?_
  filter_upwards [hL] with s hs hr v hv hv' htop hdist
  obtain ⟨hj, hi, hn⟩ := hv
  have hi' := at_selected hα hi
  have hm : max N L ≤ v-d := Nat.le_sub_of_add_le hv'
  have hvd : d ≤ v := (Nat.le_add_left d _).trans hv'
  have hw := hs hr (v-d) v (Nat.sub_add_cancel hvd) ((le_max_right ..).trans hm)
    htop hdist hi' (at_selected hα hj)
  have hlow := hN (v-d) ((le_max_left ..).trans hm) critical hi'
  exact hn (normalize (β := critical) (i := v-d) (j := v) hc hlow hC hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse
