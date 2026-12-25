module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.Kernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.Laplace
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Summable

/-! The lattice Laplacian of an observable against one spin on a dyadic shell,
reconnect/prefix.md (5): the six reflected squares of the observable times the
energy of the shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 IsReflectionPositiveState Normal)
open QuantumFieldTheory.SpinField
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction (Estimate)
open QuantumFieldTheory.SpinField.OrderedPhase.Spectral (corr)
open Radial (rad lap excess shell)
open Ratio (IsLocal evenPart sixfold signal)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β K : ℝ}
  {U : SpinConfiguration N → ℂ} {m : ℕ}

theorem lap_scale (a : ℝ) (f : Site → ℝ) : lap (fun x => a * f x) = fun x => a * lap f x := by
  funext x
  simp only [lap,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem lap_add (f g : Site → ℝ) (x : Site) : lap (fun x => f x + g x) x = lap f x + lap g x := by
  simp only [lap,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Each component carries half of the planar two-point function. -/
theorem lag_spin (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (c : Fin 2) :
    lag ν.toMeasure (part (spin i j) c) (part (spin i j) c) =
      fun x => 1/2 * charge i j 1 ν x := by
  obtain ⟨hr,hs,_⟩ := Current.signed h
  funext x
  have hc := part_continuous (spin_local (i := i) (j := j) 0).continuous c
  have hx : Continuous fun σ : SpinConfiguration N => part (spin i j) c
      (QFTInfra.LatticeMaximalCorrelation.translate x σ) := hc.comp (translate_continuous x)
  have h1 : lag ν.toMeasure (part (spin i j) c) (part (spin i j) c) x =
      ∫ σ, part (spin i j) c σ * part (spin i j) c
        (QFTInfra.LatticeMaximalCorrelation.translate x σ) ∂ν.toMeasure := by
    change covariance (part (spin i j) c) (fun σ => part (spin i j) c
      (QFTInfra.LatticeMaximalCorrelation.translate x σ)) ν.toMeasure = _
    rw [covariance_eq_sub (hc.memLp_of_hasCompactSupport (.of_compactSpace _))
      (hx.memLp_of_hasCompactSupport (.of_compactSpace _)),
      part_mean hs hij (spin_local 0),zero_mul,sub_zero]
    rfl
  have h2 (k : Fin N) := charge_corr h k k x
  have h3 : charge i i 1 ν x = charge i j 1 ν x := by
    rw [Current.charge_one h,Current.charge_one h]
  have h4 : charge j j 1 ν x = charge i j 1 ν x := by
    rw [Current.charge_one h,Current.charge_one h]
  have h5 (k : Fin N) (hk : ∀ σ : SpinConfiguration N, part (spin i j) c σ = (σ 0).val k) :
      lag ν.toMeasure (part (spin i j) c) (part (spin i j) c) x = corr ν (spinCoordinate N k) x := by
    rw [h1]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [hk]
    change (σ 0).val k * (σ (x+0)).val k = (σ 0).val k * (σ x).val k
    rw [add_zero]
  fin_cases c
  · have h6 := h5 i fun σ => by simp [part,spin,coord]
    have h7 := h2 i
    rw [h3] at h7
    simp only at h6 ⊢
    rw [h6,h7]
    ring
  · have h6 := h5 j fun σ => by simp [part,spin,coord]
    have h7 := h2 j
    rw [h4] at h7
    simp only at h6 ⊢
    rw [h6,h7]
    ring

/-- The inserted kernel on a shell against its energy. -/
theorem excess_dominates (h : Threshold.BoundaryState β ν) (i j : Fin N) : ∃ C, 0 ≤ C ∧
    ∀ n t : ℕ, 2 ≤ t → 2^n ≤ t →
      lap (lap (charge i j 1 ν)) (axis t) ≤ C * excess (charge i j 1 ν) n / 32^n := by
  have hb := (base h i j).inserted
  obtain ⟨B,hB⟩ := hb.bounded
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine ⟨1 + 32^5 * B,by positivity,fun n t ht hl => ?_⟩
  have he := (base h i j).excess_pos n
  rcases lt_or_ge n 6 with h6 | h6
  · rw [excess,ite_eq_left h6,mul_one]
    refine (le_abs_self _).trans ((hB _).trans ?_)
    rw [le_div_iff₀ (by positivity)]
    have h7 : (32:ℝ)^n ≤ 32^5 := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  · have h7 : 2^(n-3) ≤ t := (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)).trans hl
    have h8 := hb.axis_antitone (s := 2^(n-3)) (t := t) (by
      calc 2*1 = 2^1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)) h7
    refine h8.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h9 : 32^n * lap (lap (charge i j 1 ν)) (axis (2^(n-3))) ≤ excess (charge i j 1 ν) n := by
      rw [excess,ite_eq_right (by omega)]
      exact le_add_of_nonneg_left (by positivity)
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 32^5) hB0) he.le]

/-- Reconnect/prefix.md (5), second bound, on one shell. -/
theorem signal_lap (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hK : 0 < K)
    (he : Estimate (Spin N) K) : ∃ C, 0 ≤ C ∧ ∀ (U : SpinConfiguration N → ℂ) (m : ℕ),
    IsLocal i j U (2^m) → ∀ n x, m + 3 ≤ n → x ∈ shell n →
      |lap (signal i j ν U) x| ≤
        C * Real.sqrt (sixfold ν U (2^(m+2)) * excess (charge i j 1 ν) n) / 8^n := by
  obtain ⟨hr,hs,_⟩ := Current.signed h
  obtain ⟨C₁,hC₁,hD⟩ := excess_dominates h i j
  refine ⟨2 * Real.sqrt (K*C₁),by positivity,fun U m hU n x hn hx => ?_⟩
  obtain ⟨h1,h2,h3,h4⟩ := scale_card m
  have hB := sixfold_pos hr hU
  have hex := (base h i j).excess_pos n
  obtain ⟨a,ha⟩ := Radial.exists_rad x
  have hrad := (Radial.mem_shell.mp hx).1
  have hpow : 2^(m+3) ≤ 2^n := Nat.pow_le_pow_right two_pos hn
  have hm1 : 1 ≤ 2^m := Nat.one_le_two_pow
  have hD0 : (0:ℝ) < (2^(m+2) : ℕ) := by positivity
  have ht0 : (0:ℝ) < rad x := by exact_mod_cast (by omega : 0 < rad x)
  have hc (c : Fin 2) : |lap (lag ν.toMeasure (part (evenPart U) c) (part (spin i j) c)) x| ≤
      Real.sqrt (K*C₁) * Real.sqrt (sixfold ν U (2^(m+2)) * excess (charge i j 1 ν) n) / 8^n := by
    have h5 := lap_lag hr (part_ball (even_local hU) c)
      (part_ball (spin_local (i := i) (j := j) 0) c) (fun σ ω h => by
        have h6 : spin i j σ = spin i j ω := by rw [spin,spin,h]
        simp only [part,h6]) hm1 (x := x) (i := a) (by omega)
    have h6 := price_decay he hr (part_ball (even_local hU) c) h1 h2
      (P := sixfold ν U (2^(m+2)) / (2^(m+2) : ℕ)) (by positivity)
      (even_priced hs hr hij hU h3 (by positivity) c) a (u := x a) (by omega)
    rw [lag_spin h hij,lap_scale,lap_scale] at h5
    have h7 : lap (lap (charge i j 1 ν)) (Pi.single a (-x a)) ≤
        lap (lap (charge i j 1 ν)) (axis (rad x)) := by
      have h8 : rad (Pi.single a (-x a) : Site) = rad x := by
        rw [← ha]
        apply le_antisymm
        · refine Finset.sup_le fun l _ => ?_
          by_cases hl : l = a
          · subst hl; simp
          · simp [hl]
        · refine (le_of_eq ?_).trans (le_rad _ a)
          simp
      have h9 := (base h i j).inserted.dominated (x := Pi.single a (-x a)) (by omega)
      rw [h8] at h9
      exact (le_abs_self _).trans h9
    have h8 := hD n (rad x) (by omega) hrad
    have h9 := (base h i j).inserted.axis_nonneg (t := rad x) (by omega)
    rw [ha] at h6
    have h10 : (2:ℝ)^n ≤ rad x := by exact_mod_cast hrad
    have h11 : lap (lag ν.toMeasure (part (evenPart U) c) (part (spin i j) c)) x ^ 2 ≤
        (Real.sqrt (K*C₁) * Real.sqrt (sixfold ν U (2^(m+2)) * excess (charge i j 1 ν) n) / 8^n)^2 := by
      have h12 : K * (sixfold ν U (2^(m+2)) / (2^(m+2) : ℕ)) * (2*2^(m+2) : ℕ) / rad x =
          2 * K * sixfold ν U (2^(m+2)) / rad x := by
        push_cast
        field_simp
      rw [h12] at h6
      have h13 : (Normal.axis a).reflectedCov ν.toMeasure (x a) (part (evenPart U) c) *
          (1/2 * lap (lap (charge i j 1 ν)) (Pi.single a (-x a))) ≤
          (2 * K * sixfold ν U (2^(m+2)) / 2^n) *
            (1/2 * (C₁ * excess (charge i j 1 ν) n / 32^n)) := by
        have h14 : 2 * K * sixfold ν U (2^(m+2)) / rad x ≤ 2 * K * sixfold ν U (2^(m+2)) / 2^n := by
          gcongr
        have h15 : 1/2 * lap (lap (charge i j 1 ν)) (Pi.single a (-x a)) ≤
            1/2 * (C₁ * excess (charge i j 1 ν) n / 32^n) :=
          mul_le_mul_of_nonneg_left (h7.trans h8) (by norm_num)
        exact (mul_le_mul_of_nonneg_left h15 h6.1).trans
          (mul_le_mul_of_nonneg_right (h6.2.trans h14) (by positivity))
      refine (h5.trans h13).trans_eq ?_
      rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
        show ((8:ℝ)^n)^2 = 2^n * 32^n by rw [← pow_mul,mul_comm n,pow_mul,← mul_pow]; norm_num]
      field_simp
    exact abs_le_of_sq_le_sq h11 (by positivity)
  have h5 : signal i j ν U = fun y => lag ν.toMeasure (part (evenPart U) 0) (part (spin i j) 0) y +
      lag ν.toMeasure (part (evenPart U) 1) (part (spin i j) 1) y := by
    rw [signal_cross hs hij hU]
    funext y
    simp only [cross,Fin.sum_univ_two,lag]
  rw [h5,lap_add]
  refine (abs_add_le _ _).trans ((add_le_add (hc 0) (hc 1)).trans_eq ?_)
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
