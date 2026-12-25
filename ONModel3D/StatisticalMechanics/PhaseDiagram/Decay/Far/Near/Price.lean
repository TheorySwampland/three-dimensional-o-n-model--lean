module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near.Reflect

/-! The two real parts of a local observable of charge one against one spin: the value, one
lattice step and the lattice Laplacian, with the root of the six reflected squares,
non-gaussianity/arrival/flux.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2)
open QuantumFieldTheory.SpinField
open QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction (Estimate)
open Infrared (step)
open Radial (rad lap excess shell)
open Ratio (IsLocal sixfold)
open Energy

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β K : ℝ}
  {U : SpinConfiguration N → ℂ} {m : ℕ}

theorem rad_single (a : Fin 3) (s : ℤ) : rad (Pi.single a s : Site) = s.natAbs := by
  apply le_antisymm
  · refine Finset.sup_le fun l _ => ?_
    by_cases hl : l = a
    · subst hl; simp
    · simp [hl]
  · refine (le_of_eq ?_).trans (Radial.natAbs_le_rad _ a)
    simp

/-- The reflected square of one real part of the observable decays with the distance. -/
theorem part_decay (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hK : 0 < K)
    (he : Estimate (Spin N) K) (hU : IsLocal i j U (2 ^ m)) (c : Fin 2) (a : Fin 3) {u : ℤ}
    (hu : 2 ^ (m + 3) ≤ u.natAbs) :
    0 ≤ (Normal.axis a).reflectedCov ν.toMeasure u (part U c) ∧
      (Normal.axis a).reflectedCov ν.toMeasure u (part U c) ≤
        2 * K * sixfold ν U (2 ^ (m + 2)) / u.natAbs := by
  obtain ⟨hr, hs, _⟩ := Current.signed h
  obtain ⟨h1, h2, h3, h4⟩ := scale_card m
  have hB := sixfold_pos hr hU
  have hD0 : (0:ℝ) < (2 ^ (m + 2) : ℕ) := by positivity
  have hpos (k : Fin 3) := echo_nonneg hr hU h3 k
  have hle (k : Fin 3) : Ratio.echo ν U (.axis k) (2 * (2 ^ (m + 2) : ℕ)) +
      Ratio.echo ν U (.axis k) (-(2 * (2 ^ (m + 2) : ℕ))) ≤
        sixfold ν U (2 ^ (m + 2)) / (2 ^ (m + 2) : ℕ) := by
    rw [sixfold, mul_div_cancel_left₀ _ hD0.ne']
    exact Finset.single_le_sum (f := fun k : Fin 3 => Ratio.echo ν U (.axis k) (2 * (2 ^ (m + 2) : ℕ)) +
      Ratio.echo ν U (.axis k) (-(2 * (2 ^ (m + 2) : ℕ))))
      (fun k _ => add_nonneg (hpos k).1 (hpos k).2) (Finset.mem_univ k)
  have h5 := price_decay he hr (part_ball hU c) h1 h2
    (P := sixfold ν U (2 ^ (m + 2)) / (2 ^ (m + 2) : ℕ)) (by positivity)
    (part_priced hs hr hij hU h3 (fun k => ⟨by linarith [hle k, (hpos k).2],
      by linarith [hle k, (hpos k).1]⟩) c) a (u := u) (by omega)
  refine ⟨h5.1, h5.2.trans_eq ?_⟩
  push_cast
  field_simp

/-- The three bounds for one real part. -/
theorem exists_part (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : SpinConfiguration N → ℂ) (m : ℕ), IsLocal i j U (2 ^ m) →
      ∀ (c : Fin 2) (x : Site), 2 ^ (m + 3) ≤ rad x → 64 ≤ rad x →
        |lag ν.toMeasure (part U c) (part (spin i j) c) x| ≤
          C * √(sixfold ν U (2 ^ (m + 2))) / rad x ∧
        (∀ k, |lag ν.toMeasure (part U c) (part (spin i j) c) (x + step k) -
          lag ν.toMeasure (part U c) (part (spin i j) c) x| ≤
            C * √(sixfold ν U (2 ^ (m + 2))) / (rad x : ℝ) ^ 2) ∧
        ∀ n, x ∈ shell n → |lap (lag ν.toMeasure (part U c) (part (spin i j) c)) x| ≤
          C * √(sixfold ν U (2 ^ (m + 2))) * √(excess (charge i j 1 ν) n) / 8 ^ n := by
  obtain ⟨hr, hs, _⟩ := Current.signed h
  obtain ⟨K, hK, he⟩ := NonGaussian.Harmonic.Prediction.estimate (Spin N)
  obtain ⟨A, hA⟩ := charge_far h hij
  obtain ⟨C₁, hC₁, hI⟩ := excess_dominates h i j
  have hA0 := hA.nonneg
  refine ⟨√(8 * K * A) + √(K * C₁) + 1, by positivity, fun U m hU c x hx h64 => ?_⟩
  obtain ⟨a, ha⟩ := Radial.exists_rad x
  have hB := sixfold_pos hr hU
  set B := sixfold ν U (2 ^ (m + 2))
  have hsite : ∀ σ ω : SpinConfiguration N, σ 0 = ω 0 →
      part (spin i j) c σ = part (spin i j) c ω := fun σ ω h => by
    have h6 : spin i j σ = spin i j ω := by rw [spin, spin, h]
    simp only [part, h6]
  have hball := part_ball (ν := ν) hU c
  have hspin := part_ball (ν := ν) (spin_local (i := i) (j := j) 0) c
  obtain ⟨hR0, hR⟩ := part_decay h hij hK he hU c a (u := x a) (by omega)
  have h2m : 2 * 2 ^ m ≤ (x a).natAbs := by
    have := (scale_card m).2.1
    have := (scale_card m).2.2.2
    omega
  rw [ha] at hR
  have ht0 : (0:ℝ) < rad x := by exact_mod_cast (by omega : 0 < rad x)
  set t : ℝ := (rad x : ℝ)
  set z : Site := Pi.single a (-x a)
  have hz : rad z = rad x := by rw [rad_single, Int.natAbs_neg, ha]
  -- a square root step common to the three bounds
  have hroot {f s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) (h : f ^ 2 ≤ q * B / s ^ 2)
      (hle : √q ≤ √(8 * K * A) + √(K * C₁) + 1) :
      |f| ≤ (√(8 * K * A) + √(K * C₁) + 1) * √B / s := by
    refine (abs_le_of_sq_le_sq (b := √q * √B / s) ?_ (by positivity)).trans (by gcongr)
    rwa [div_pow, mul_pow, Real.sq_sqrt hq, Real.sq_sqrt hB]
  have hq1 : √(8 * K * A) ≤ √(8 * K * A) + √(K * C₁) + 1 := by
    linarith [Real.sqrt_nonneg (K * C₁)]
  refine ⟨hroot ht0 (by positivity) ?_ hq1, fun k => hroot (by positivity) (by positivity) ?_ hq1,
    fun n hn => ?_⟩
  · refine (value_lag hr hball hspin hsite h2m).trans ?_
    rw [lag_spin h hij]
    have h1 : 1 / 2 * charge i j 1 ν z ≤ A / t := by
      have h2 := (le_abs_self _).trans (hA.value z (by omega))
      rw [hz] at h2
      have h3 : 0 ≤ A / t := by positivity
      linarith
    refine (mul_le_mul_of_nonneg_left h1 hR0).trans
      ((mul_le_mul_of_nonneg_right hR (by positivity)).trans ?_)
    rw [div_mul_div_comm, ← sq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_nonneg (mul_nonneg hK.le hA0) hB]
  · refine (step_lag hr hball hspin hsite Nat.one_le_two_pow h2m k (D := 4 * A / t ^ 3) hR0
      fun y hy => ?_).trans ?_
    · have h1 : t ≤ 2 * rad y ∧ 32 ≤ rad y := by
        have h2 : rad x ≤ rad y + 1 := by
          rcases hy with rfl | rfl
          · exact hz.ge.trans (Nat.le_succ _)
          · have h3 := Radial.rad_add_le (z - step k) (step k)
            rwa [sub_add_cancel, hz, show rad (step k) = 1 from rad_single k 1] at h3
        refine ⟨?_, by omega⟩
        change (rad x : ℝ) ≤ _
        exact_mod_cast (by omega : rad x ≤ 2 * rad y)
      have hy0 : (0:ℝ) < rad y := by exact_mod_cast (by omega : 0 < rad y)
      have h3 := hA.curve y k h1.2
      simp only [lag_spin h hij]
      rw [show 1 / 2 * charge i j 1 ν (y + step k) - 2 * (1 / 2 * charge i j 1 ν y) +
        1 / 2 * charge i j 1 ν (y - step k) = 1 / 2 * (charge i j 1 ν (y + step k) -
          2 * charge i j 1 ν y + charge i j 1 ν (y - step k)) by ring, abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
      have h4 : A / (rad y : ℝ) ^ 3 ≤ 8 * A / t ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc A * t ^ 3 ≤ A * (2 * rad y) ^ 3 := by gcongr; exact h1.1
          _ = _ := by ring
      have h5 : 8 * A / t ^ 3 = 2 * (4 * A / t ^ 3) := by ring
      linarith
    · refine (mul_le_mul_of_nonneg_right hR (by positivity)).trans_eq ?_
      field_simp
      ring
  · have hex := (base h i j).excess_pos n
    have hrad := (Radial.mem_shell.mp hn).1
    have h1 := lap_lag hr hball hspin hsite Nat.one_le_two_pow h2m
    rw [lag_spin h hij, lap_scale, lap_scale] at h1
    have h2 : lap (lap (charge i j 1 ν)) z ≤ C₁ * excess (charge i j 1 ν) n / 32 ^ n := by
      have h3 := (base h i j).inserted.dominated (x := z) (by omega)
      rw [hz] at h3
      exact ((le_abs_self _).trans h3).trans (hI n (rad x) (by omega) hrad)
    have h3 : (2:ℝ) ^ n ≤ t := by
      change _ ≤ (rad x : ℝ)
      exact_mod_cast hrad
    have h4 : (Normal.axis a).reflectedCov ν.toMeasure (x a) (part U c) *
        (1 / 2 * lap (lap (charge i j 1 ν)) z) ≤
          (2 * K * B / 2 ^ n) * (1 / 2 * (C₁ * excess (charge i j 1 ν) n / 32 ^ n)) := by
      have h5 : 2 * K * B / t ≤ 2 * K * B / 2 ^ n := by gcongr
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num)) hR0).trans
        (mul_le_mul_of_nonneg_right (hR.trans h5) (by positivity))
    refine (abs_le_of_sq_le_sq (b := √(K * C₁) * √B * √(excess (charge i j 1 ν) n) / 8 ^ n) ?_
      (by positivity)).trans ?_
    · refine (h1.trans h4).trans_eq ?_
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hB,
        Real.sq_sqrt hex.le, show ((8:ℝ) ^ n) ^ 2 = 2 ^ n * 32 ^ n by
          rw [← pow_mul, mul_comm n, pow_mul, ← mul_pow]; norm_num]
      field_simp
    · gcongr
      linarith [Real.sqrt_nonneg (8 * K * A)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near
end
