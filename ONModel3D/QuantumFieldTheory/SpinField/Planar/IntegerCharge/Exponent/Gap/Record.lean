module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Gap.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log.Block
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Peak
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recurring pairs of charge records. If each allowed gap occurred
only finitely often, the tilted maximum on a late block would gain
at most the increment in the M steps before a maximizing index.
The resulting bound on its slope contradicts the charge floor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Gap

open NonGaussian Scaling Scaling.Collision Triple Filter QFTInfra.Foundation
open Growth.History (peak peak_at peak_mono le_peak charge)
open Budget (IsRecord)
open Qualification (amplitude_pos amplitude_antitone)

private theorem peak_increment {f : ℕ → ℝ}
    (h : ∀ i j : ℕ, i ≤ j → f j - f i ≤ 2 * ((j : ℝ) - i)) (i m : ℕ) :
    peak f (i + m) - peak f i ≤ 2 * m := by
  obtain ⟨b,hb,he⟩ := peak_at f (i + m)
  rw [he]
  rcases le_total b i with hi | hi
  · exact (sub_nonpos.mpr (le_peak f hi)).trans (by positivity)
  have hle : (b : ℝ) ≤ i + (m : ℝ) := by exact_mod_cast hb
  linarith only [hle,h i b hi,le_peak f (le_refl i)]

private theorem recurring {u : ℕ → ℝ} {p : ℝ}
    (hs : ∀ i j : ℕ, i ≤ j → (u j - p * j) - (u i - p * i) ≤ 2 * ((j : ℝ) - i))
    (hl : ∃ᶠ j : ℕ in atTop, (j : ℝ) / 16 ≤ u j - p * j) (M : ℕ) (hM : 0 < M) :
    ∃ m ≥ M, ∃ᶠ i : ℕ in atTop, IsRecord u p i ∧ IsRecord u p (i + m) := by
  let f (i : ℕ) := u i - p * i
  have inc := peak_increment (f := f) hs
  have witness (n : ℕ) : ∃ b ≤ n, IsRecord u p b ∧ peak f n = f b := by
    obtain ⟨b,hb,he⟩ := peak_at f n
    exact ⟨b,hb,fun j hj => (le_peak f (hj.trans hb)).trans_eq he,he⟩
  by_contra hbad
  have avoid : ∀ᶠ i : ℕ in atTop, ∀ m ∈ Finset.Icc M (64 * M),
      ¬ (IsRecord u p i ∧ IsRecord u p (i + m)) := by
    refine (eventually_all_finset _).mpr fun m hm => not_frequently.mp ?_
    exact fun h => hbad ⟨m,(Finset.mem_Icc.mp hm).1,h⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp avoid
  have block : ∀ᶠ i : ℕ in atTop,
      peak f (i + 64 * M) - peak f i ≤ 1 / 32 * (↑(64 * M : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop N] with i hi
    obtain ⟨b,hb,rb,eb⟩ := witness (i + 64 * M)
    obtain ⟨a,ha,ra,ea⟩ := witness (b - M)
    have hai : a ≤ i := by
      by_contra! hia
      apply hN a (hi.trans hia.le) (b - a) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
      exact ⟨ra,by rwa [Nat.add_sub_of_le (by omega : a ≤ b)]⟩
    have hb' := le_peak f (show b ≤ b - M + M by omega)
    have ha' := le_peak f hai
    rw [eb,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hb',ha',ea,inc (b - M) M]
  have step : ∃ B : ℝ, ∀ i, |peak f (i + 1) - peak f i| ≤ B := by
    refine ⟨2,fun i => ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (peak_mono f (Nat.le_succ i)))]
    simpa using inc i 1
  obtain ⟨D,_,hd⟩ := Log.of_block (m := 64 * M) (by positivity) block step
  have hlarge : ∀ᶠ j : ℕ in atTop, 32 * (D + peak f 0) < (j : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨j,hj,hj'⟩ := (hl.and_eventually hlarge).exists
  have hu := hd 0 j (Nat.zero_le _)
  rw [Nat.cast_zero,sub_zero] at hu
  linarith only [hu,hj',hj.trans (le_peak f (le_refl j))]

theorem select {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    (h : Magnetic ν S z μ Δ) : ∃ H : ℝ, 1 ≤ H ∧ Select ν H := by
  have hs (i j : ℕ) (hij : i ≤ j) : charge ν j - -(13 / 8) * j -
      (charge ν i - -(13 / 8) * i) ≤ 2 * ((j : ℝ) - i) := by
    have ha : charge ν j ≤ charge ν i :=
      Real.logb_le_logb_of_le one_lt_two (amplitude_pos h.free _)
        (amplitude_antitone h.free (Nat.pow_le_pow_right (by decide) hij))
    linarith only [ha,(Nat.cast_le.mpr hij : (i : ℝ) ≤ j)]
  have hl : ∃ᶠ j : ℕ in atTop, (j : ℝ) / 16 ≤ charge ν j - -(13 / 8) * j := by
    refine (h.chargeFloor (1 / 16) (by norm_num)).mono fun j hj => ?_
    linarith only [hj]
  obtain ⟨C,hC,hc⟩ := h.ordinary (p := 3 - initial.val)
    (by norm_num [initial]) (by change 3 - 13 / 8 < _; linarith only [h.small])
  refine ⟨max C ((2 : ℝ) ^ initial.val),hC.trans (le_max_left ..),fun M => ?_⟩
  obtain ⟨m,hm,hr⟩ := recurring hs hl (M + 1) (Nat.succ_pos M)
  refine ⟨m,(Nat.le_succ M).trans hm,hr.mono fun i hi => ⟨?_,hi.2⟩⟩
  have hb := Long.Range.regular_of_record (amplitude_pos h.free) (amplitude_antitone h.free)
    (p := initial.val) (by norm_num [initial]) hi.1
  exact ⟨Growth.Return.enlarge (hc i) (Threshold.boxSum_pos h.free _) (le_max_left ..),
    Growth.Return.enlarge hb (amplitude_pos h.free _) (le_max_right ..)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Gap
