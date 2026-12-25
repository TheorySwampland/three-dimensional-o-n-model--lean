module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Window

/-! One double label of a box against one or two far windows, arrival/remote.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Filter Finset MeasureTheory
open Duration (Window windowed two unit)
open Growth (envelope triple)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
  {a b A B C : ℝ} {R₀ : ℕ}

/-- The response at the sites of the box. -/
theorem remote_inner (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (p : IsProfile i j ν A B C R₀)
    (ha : 0 < a) {R S : ℕ} (hS : 0 < S) (hR : 512 * (R:ℝ) ≤ a * S) {f : Window}
    (hf : IsRemote a b S f) {z : Site} (hz : radius z ≤ 4 * R) :
    two i j ν (unit z) f ≤ 4 * B / a / S * total f := by
  have hS' : (0:ℝ) < S := Nat.cast_pos.mpr hS
  rw [unit_sum h.stationary, mul_comm]
  refine hf.sum_le fun y hy => ?_
  have h1 := hf.apart hS hR hz hy
  have h2 : (0:ℝ) < radius (y - z) := lt_of_lt_of_le (by positivity) h1
  refine (Growth.charge_le_axis h hij one_ne_zero _).trans ((p.upper _ (by exact_mod_cast h2)).trans ?_)
  rw [div_div, div_le_div_iff₀ h2 (by positivity)]
  have := p.pos.2.1
  nlinarith

/-- One near ordinary label. -/
theorem remote_mixed (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (p : IsProfile i j ν A B C R₀)
    (ha : 0 < a) : ∃ K : ℝ, 0 < K ∧ ∀ (R S : ℕ), 0 < S → 512 * (R:ℝ) ≤ a * S → ∀ f : Window,
      IsRemote a b S f → ∀ x z : Site, radius x ≤ 4 * R → radius z ≤ 4 * R → z ≠ x →
        windowed i j ν {unit x, unit x} {unit z, f} ≤ K * √R / S *
          (envelope i j ν (5 / 4) (radius (z - x)) * √(axial i j ν (radius (z - x)))) * total f := by
  obtain ⟨K, hK, ht⟩ := triple_far h hij (by norm_num : (0:ℝ) ≤ 5 / 4)
  obtain ⟨hA, hB, -⟩ := p.pos
  refine ⟨K * √8 * √((8 * B + 3) / A) * (4 / a), by positivity,
    fun R S hS hR f hf x z hx hz hzx => ?_⟩
  have hS' : (0:ℝ) < S := Nat.cast_pos.mpr hS
  set t := radius (z - x)
  have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr fun h0 =>
    hzx (sub_eq_zero.mp (Growth.radius_eq_zero.mp h0))
  have ht2 : t ≤ 8 * R := by
    have h1 := Growth.radius_triangle z 0 x
    rw [sub_zero, zero_sub, Growth.radius_neg] at h1
    omega
  have hE := ((Growth.profile h hij).envelope_pos (ρ := 5 / 4) ht1).le
  rw [near_sum, mul_comm]
  refine hf.sum_le fun y hy => ?_
  have h1 := hf.apart hS hR hx hy
  have h2 : (0:ℝ) < radius (y - x) := lt_of_lt_of_le (by positivity) h1
  have h3 : 16 * t ≤ radius (y - x) := by
    have : (16:ℝ) * t ≤ radius (y - x) := by
      have h4 : (t:ℝ) ≤ 8 * R := by exact_mod_cast ht2
      linarith
    exact_mod_cast this
  refine (ht x z y ht1 h3).trans ?_
  have h4 : √(t:ℝ) ≤ √8 * √R := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast ht2)
  have h5 : √(axial i j ν (t / 4)) ≤ √((8 * B + 3) / A) * √(axial i j ν t) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (p.quarter
      ((le_abs_self _).trans (Growth.abs_charge_le_one hij h.stationary 1 _)) ht1)
  calc _ ≤ K * (√8 * √R) * envelope i j ν (5 / 4) t * (√((8 * B + 3) / A) * √(axial i j ν t)) /
          (a * S / 4) := by gcongr
    _ = _ := by field_simp

/-- Two far windows at one double label. -/
theorem remote_both (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (p : IsProfile i j ν A B C R₀)
    (ha : 0 < a) : ∃ K : ℝ, 0 < K ∧ ∀ (R S : ℕ), 0 < S → R₀ ≤ R → 1 ≤ R → 512 * (R:ℝ) ≤ a * S →
      ∀ f g : Window, IsRemote a b S f → IsRemote a b S g → ∀ x : Site, radius x ≤ 4 * R →
        windowed i j ν {unit x, unit x} {f, g} ≤
          K * R / S ^ 2 * envelope i j ν (5 / 4) (4 * R) * (total f * total g) := by
  obtain ⟨K, hK, ht⟩ := Leg.triple_pair h hij (by norm_num : (0:ℝ) ≤ 5 / 4)
  obtain ⟨hA, hB, hC⟩ := p.pos
  have pr := Growth.profile h hij
  refine ⟨K * (C * (C * (4 / A) * (8 * B / a))) * (8 * B / a), by positivity,
    fun R S hS hR₀ hR1 hR f g hf hg x hx => ?_⟩
  have hS' : (0:ℝ) < S := Nat.cast_pos.mpr hS
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR1
  -- a radius below all distances
  set s := ⌊a * S / 4⌋₊
  have hs1 : (s:ℝ) ≤ a * S / 4 := Nat.floor_le (by positivity)
  have hs2 : a * S / 8 ≤ s := by
    have := Nat.lt_floor_add_one (a * S / 4)
    linarith
  have hs3 : 4 * R ≤ s := by
    have : (4:ℝ) * R ≤ s := by linarith
    exact_mod_cast this
  have hs4 : 1 ≤ s := by omega
  have hs5 : (0:ℝ) < s := by exact_mod_cast hs4
  have hE := (pr.envelope_pos (ρ := 5 / 4) (by omega : 1 ≤ 4 * R)).le
  -- the values there
  have e1 : axial i j ν s ≤ 8 * B / a / S := by
    refine (p.upper s hs4).trans ?_
    rw [div_div, div_le_div_iff₀ hs5 (by positivity)]
    nlinarith
  have e2 : double i j ν s ≤ C * (4 / A) * (8 * B / a) * R / S * envelope i j ν (5 / 4) (4 * R) := by
    have h1 := p.ratio (4 * R) s (by omega) (by omega) hs3
    have h2 := p.lower (4 * R) (by omega)
    have hd : 0 ≤ double i j ν s := Real.sqrt_nonneg _
    have h3 : A / (4 * R) * double i j ν s ≤
        C * (8 * B / a / S * envelope i j ν (5 / 4) (4 * R)) := by
      push_cast at h2
      exact (mul_le_mul_of_nonneg_right h2 hd).trans (h1.trans (by gcongr))
    have h4 : double i j ν s = 4 * R / A * (A / (4 * R) * double i j ν s) := by field_simp
    rw [h4]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    field_simp
  have e3 := (p.record s (by omega)).2
  have e4 : envelope i j ν (5 / 4) s ≤
      C * (C * (4 / A) * (8 * B / a)) * R / S * envelope i j ν (5 / 4) (4 * R) := by
    refine e3.trans ((mul_le_mul_of_nonneg_left e2 hC.le).trans_eq ?_)
    ring
  have key (y y' : Site) (hy : y ∈ f.support) (hy' : y' ∈ g.support) : triple i j ν x y y' ≤
      K * (C * (C * (4 / A) * (8 * B / a))) * (8 * B / a) * R / S ^ 2 *
        envelope i j ν (5 / 4) (4 * R) := by
    have h1 : s ≤ radius (y - x) := by exact_mod_cast hs1.trans (hf.apart hS hR hx hy)
    have h2 : s ≤ radius (y' - x) := by exact_mod_cast hs1.trans (hg.apart hS hR hx hy')
    have h3 := ht x y y' (hs4.trans h1) (hs4.trans h2)
    have hanti := Growth.axial_anti h hij
    have h4 : √(axial i j ν (radius (y - x))) * √(axial i j ν (radius (y' - x))) ≤ axial i j ν s := by
      refine (mul_le_mul (Real.sqrt_le_sqrt (hanti h1)) (Real.sqrt_le_sqrt (hanti h2))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
      exact Real.mul_self_sqrt (Growth.axial_pos h hij s).le
    have h5 : envelope i j ν (5 / 4) (min (radius (y - x)) (radius (y' - x))) ≤
        envelope i j ν (5 / 4) s := pr.envelope_anti (by norm_num) hs4 (le_min h1 h2)
    refine h3.trans ?_
    have hEs := (pr.envelope_pos (ρ := 5 / 4) hs4).le
    calc _ ≤ K * envelope i j ν (5 / 4) s * axial i j ν s := by gcongr
      _ ≤ K * (C * (C * (4 / A) * (8 * B / a)) * R / S * envelope i j ν (5 / 4) (4 * R)) *
          (8 * B / a / S) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left e4 hK.le) e1 (Growth.axial_pos h hij s).le ?_
            positivity
      _ = _ := by field_simp
  rw [far_sum]
  set T := K * (C * (C * (4 / A) * (8 * B / a))) * (8 * B / a) * R / S ^ 2 * envelope i j ν (5 / 4) (4 * R)
  calc _ = ∑ y ∈ f.support, f y * ∑ y' ∈ g.support, g y' * triple i j ν x y y' :=
        sum_congr rfl fun y _ => by rw [mul_sum]; exact sum_congr rfl fun y' _ => by ring
    _ ≤ total f * (total g * T) := hf.sum_le fun y hy => hg.sum_le fun y' hy' => key y y' hy hy'
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
