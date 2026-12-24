module

public import ONModel3D.StatisticalMechanics.Stiffness.Window.Table
public import ONModel3D.StatisticalMechanics.Stiffness.Window.Scale
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Result

/-! At zero magnetization the normalized pressure increase of a small constant
rotation is at most the curvature of the transverse wave of any fixed
frequency, up to an arbitrarily small error, continuity/pressure-stiffness.md,
(1). The lengths of the alternating table depend on the frequency and the
error, and the rotation is small compared to these lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Window

open Filter PhaseDiagram
open FixedCenter.Large (prismGain stiffness side)
open FixedCenter.Large.Angle (cubeForm prediction prediction_le prediction_trace_le)
open FixedCenter.Large.Fold (alternating period period_pos abs_alternating_le alternating_period)
open FixedCenter.Large.Spectrum (average average_eq_sum exists_table prismGain_le_of_average
  nonnegative)
open scoped Matrix

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

/-- For every frequency `π/q` and every error the pressure increase of all
sufficiently small rotations is bounded by the curvature of the wave. -/
theorem exists_gain (h : i ≠ j) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) {q : ℕ}
    (hq : 2 ≤ q) {δ : ℝ} (hδ : 0 < δ) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t ≤ t₀ →
      ∀ᶠ k in atTop, ∀ᶠ m in atTop, prismGain β i j (side m) (side k) t ≤
        stiffness β i j (side m) (side k) q + δ := by
  obtain ⟨n, hn, hb⟩ := exists_scale β q (show 0 < δ / 4 by positivity)
  have hn0 : 0 < n := by omega
  let l := n^4
  let m := n^8
  let k₀ := n^5
  let d := n^7
  have hl : 0 < l := by positivity
  have hm : 0 < m := by positivity
  have hd4 : 4 ≤ d := (show 4 ≤ n by omega).trans (Nat.le_self_pow (by norm_num) n)
  have hd : 1 ≤ d := by omega
  have hdm : 4 * d ≤ m := by
    have h1 := Nat.mul_le_mul_right (n^7) (show 4 ≤ n by omega)
    exact h1.trans (le_of_eq (by simp only [m]; ring))
  have hlk : 8 * l ≤ k₀ :=
    (Nat.mul_le_mul_right (n^4) hn).trans (le_of_eq (by simp only [k₀]; ring))
  have hw : m - 2 * d + 1 ≤ l^2 := by
    have h1 : l^2 = m := by simp only [l, m]; ring
    omega
  obtain ⟨L, L', K, hL, hL', hK, hT⟩ := exists_table (q := q) (nonnegative hβ.le h) hβ hz h hd hdm
    hq hl hlk hw (prediction_le hβ hz hm h hd)
  have : NeZero (period L L' K) := ⟨(period_pos hL hL' hK).ne'⟩
  obtain ⟨t₀, ht₀, hg⟩ := exists_table_gain (r := period L L' K) hβ hz h (by omega : 2 ≤ m) hd
    (by omega) (abs_alternating_le L L' K) (fun x z k => alternating_period hK L L' x z k)
    (show 0 < δ / 4 by positivity)
  refine ⟨t₀, ht₀, fun t h0 ht => ?_⟩
  have hlog : 0 ≤ 1 + Real.log (2 * (l:ℝ)) := by
    have h1 : (1:ℝ) ≤ l := by exact_mod_cast hl
    linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ 2 * l)]
  have htr : 7890075648 * (((m:ℝ)^3)⁻¹ * (k₀ * l^2 * (1 + Real.log (2 * l)) *
      (prediction N β h m d hd).trace)) ≤ 7890075648 * (((m:ℝ)^3)⁻¹ *
        (k₀ * l^2 * (1 + Real.log (2 * l)) * (900 * β^2 * m^2 / d))) := by
    have h1 := prediction_trace_le (N := N) hβ hz hm h hd4
    gcongr
  have hB : budget β q l m k₀ d ≤ δ / 4 := hb
  rw [budget] at hB
  have hmain := prismGain_le_of_average (q := q)
    (A := average (period L L' K) (cubeForm N β h m d hd (alternating L L' K)) +
      (72 * β / m + 33 * β * Real.sqrt (d / m) + δ / 4)) (B := δ / 2)
    h hβ.le hL hL' hK h0 (fun c => by
      have h1 := hg t h0 ht c
      rwa [tableForm, average_eq_sum] at h1)
    (fun ε hε => (hT ε hε).mono fun z hz' => by linarith) (show 0 < δ / 2 by positivity)
  exact hmain.mono fun k hk => hk.mono fun m hm => hm.trans (le_of_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Window
end
