module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.Insert
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.Cost

/-! Transverse fluxes in a boundary state, reconnect/prefix.md (6), (7) and
reconnect/flux.md: the flux of the two-point function is nonnegative and
decreasing, and a local observable of charge one reads a Laplace window up to a
summable error through its flux against one spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory
open QuantumFieldTheory.SpinField
open Radial (rad lap excess shell flux slice)
open Ratio (IsLocal evenPart sixfold signal own against wave Transfer)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The transverse flux of the two-point function, reconnect/prefix.md (7). -/
theorem flux_charge (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    Antitone (flux (charge i j 1 ν)) ∧ ∀ l, 0 ≤ flux (charge i j 1 ν) l := by
  obtain ⟨hr,hs,_⟩ := Current.signed h
  obtain ⟨A,hA⟩ := charge_far h hij
  have h1 (l : ℕ) := flux_fall (l := l) hr (r := 0) (part_box (spin_local (i := i) (j := j) 0))
    (part_even spin_even) (fun n _ => by
      rw [← charge_cross hs hij]
      exact hA.layer_summable n 1) (by simp)
  rw [← charge_cross hs hij] at h1
  exact ⟨antitone_nat_of_succ_le fun l => (h1 l).2,fun l => (h1 l).1⟩

/-- The transfer of a local reading to its transverse flux, with a summable
error, reconnect/flux.md and reconnect/prefix.md. -/
theorem exists_transfer (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    ∃ e : ℕ → ℝ, (∀ l, 0 ≤ e l) ∧ Summable e ∧ Transfer i j ν e := by
  obtain ⟨hr,hs,_⟩ := Current.signed h
  obtain ⟨K,hK,he⟩ := NonGaussian.Harmonic.Prediction.estimate (Spin N)
  obtain ⟨C₁,hC₁,hlap⟩ := signal_lap h hij hK he
  obtain ⟨C₂,hC₂,hshell⟩ := shell_flux
  obtain ⟨A,hA⟩ := charge_far h hij
  have hx (n : ℕ) : 0 ≤ excess (charge i j 1 ν) n := ((base h i j).excess_pos n).le
  obtain ⟨E,hE⟩ := (base h i j).excess_bounded fun _ => infrared h i j
  refine ⟨error (excess (charge i j 1 ν)),error_nonneg hx,error_summable hx (summable_energy h i j),
    2200 * (4096 * K) + (C₂*C₁)^2,by positivity,fun U m hU l hl => ?_⟩
  obtain ⟨h1,h2,h3,h4⟩ := scale_card m
  have hB := sixfold_pos hr hU
  set B := sixfold ν U (2^(m+2))
  have hown := own_far h hij hK he hU
  obtain ⟨Q,hsig⟩ := signal_far h hij hK he hU
  have hpow : 2^(m+3) ≤ 2^(l-1) := Nat.pow_le_pow_right two_pos (by omega)
  have hpow' : 2^(l-1) ≤ 2^l := Nat.pow_le_pow_right two_pos (by omega)
  have hbox : 2*2^m ≤ 2^l := h2.trans ((h4.trans_le hpow).trans hpow')
  have hF := part_box (ν := ν) (even_local hU)
  have hG := part_box (ν := ν) (spin_local (i := i) (j := j) (2^m))
  have sF (n : ℕ) : Summable fun y : ℤ × ℤ => own ν U (slice n y) - own ν U (slice (n+1) y) :=
    hown.layer_summable n 1
  have sM (n : ℕ) : Summable fun y : ℤ × ℤ =>
      signal i j ν U (slice n y) - signal i j ν U (slice (n+1) y) := hsig.layer_summable n 1
  have sG (n : ℕ) : Summable fun y : ℤ × ℤ =>
      charge i j 1 ν (slice n y) - charge i j 1 ν (slice (n+1) y) := hA.layer_summable n 1
  have hfall := flux_fall hr hF (part_even (even_even U))
    (fun n _ => by rw [← own_cross hs hij hU]; exact sF n) hbox
  have hcauchy := flux_cauchy hr hF (part_even (even_even U)) hG (part_even spin_even)
    (fun n _ => by rw [← own_cross hs hij hU]; exact sF n)
    (fun n _ => by rw [← signal_cross hs hij hU]; exact sM n)
    (fun n _ => by rw [← charge_cross hs hij]; exact sG n) hbox
  rw [← own_cross hs hij hU] at hfall hcauchy
  rw [← signal_cross hs hij hU,← charge_cross hs hij] at hcauchy
  refine ⟨hfall.1,?_,hfall.2,hcauchy,?_⟩
  · have h5 := (le_abs_self _).trans (hown.flux_bound ((h4.trans_le hpow).trans hpow'))
    refine h5.trans ?_
    nlinarith [mul_nonneg (sq_nonneg (C₂*C₁)) hB]
  obtain ⟨b,hb,hslope⟩ := hsig.slope
  let a (n : ℕ) : ℝ := if l - 1 ≤ n then C₁ * Real.sqrt (B * excess (charge i j 1 ν) n) else 0
  have ha0 (n : ℕ) : 0 ≤ a n := by simp only [a]; split_ifs <;> positivity
  have haB (n : ℕ) : a n ≤ C₁ * Real.sqrt (B * E) := by
    simp only [a]
    split_ifs
    · have := hE n
      gcongr
    · positivity
  have hg : Summable fun n : ℕ => (1/2:ℝ)^n := summable_geometric_two
  have has : Summable fun n => a n / 2^n := by
    refine Summable.of_nonneg_of_le (fun n => div_nonneg (ha0 n) (by positivity)) (fun n => ?_)
      (hg.mul_left (C₁ * Real.sqrt (B * E)))
    rw [one_div,inv_pow,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (haB n) (by positivity)
  have hmain := hshell (signal i j ν U) l b a (by omega) (fun x => hsig.even x)
    (fun x hx => (hsig.value x (by omega)).trans (by gcongr))
    (fun x k hx => hslope x k (by omega)) ha0 (fun n x hn hx => by
      simp only [a,hn,ite_true]
      exact hlap U m hU n x (by omega) hx) has
    (by
      have h5 := hsig.layer_summable (2^l) (2^l)
      rwa [← mul_two,← pow_succ] at h5)
  rw [← against_signal hr hU.continuous] at hmain
  have hsum : ∑' n, 2^l * a (n + (l-1)) / 2^(n + (l-1)) = (C₁ * Real.sqrt B) *
      ∑' n, 2^l * Real.sqrt (excess (charge i j 1 ν) (n + (l-1))) / 2^(n + (l-1)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [a,ite_eq_left (Nat.le_add_left (l-1) n)]
    rw [Real.sqrt_mul hB]
    ring
  rw [hsum] at hmain
  have hroot := root_square hx hE l
  have h5 := pow_le_pow_left₀ (abs_nonneg _) hmain 2
  rw [sq_abs] at h5
  refine h5.trans ?_
  have h6 : (C₂ * (C₁ * Real.sqrt B *
      ∑' n, 2^l * Real.sqrt (excess (charge i j 1 ν) (n + (l-1))) / 2^(n + (l-1))))^2 =
      (C₂*C₁)^2 * B *
        (∑' n, 2^l * Real.sqrt (excess (charge i j 1 ν) (n + (l-1))) / 2^(n + (l-1)))^2 := by
    rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hB]
    ring
  rw [h6]
  have h7 := error_nonneg hx l
  calc _ ≤ (C₂*C₁)^2 * B * error (excess (charge i j 1 ν)) l :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
    _ ≤ (2200 * (4096 * K) + (C₂*C₁)^2) * B * error (excess (charge i j 1 ν)) l := by
        gcongr
        exact le_add_of_nonneg_left (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
