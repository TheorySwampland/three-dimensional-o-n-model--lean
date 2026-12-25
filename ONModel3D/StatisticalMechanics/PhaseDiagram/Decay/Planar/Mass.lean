module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Result
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Scale
import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.RareSum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The growth of the second charge in xy/endpoint.md. Dyadic records of the
charge mass have a uniform fourth-moment gap. The mass is bounded by the dyadic
sum of squared box densities, and a power saving in the mass passes to the
single-arm visit (6). A power saving in the box sum gives strict decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar

open Filter MeasureTheory
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.NonGaussian
open Budget (dyadicLog)
open Threshold (visitLog)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {P : Site → ℝ}

theorem record_gap (hν : IsFreeBoundaryState β ν) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ j : ℕ in atTop,
      Budget.IsRecord (dyadicLog (Charge.mass ν)) (1/2) j → ζ ≤ Charge.gap ν (2^j) := by
  have hc : (1:ℝ) ≤ 2^(1/2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  obtain ⟨ζ,hζ,h⟩ := Charge.regular_gap hν (by norm_num : (0:ℝ) < 1/2) hc
    (Dipole.fixed_leg_bound hν) (Dipole.across_bound hν)
    (Encounter.encounter_bound hν (by norm_num) hc)
  have ht : Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  exact ⟨ζ,hζ,(ht.eventually h).mono fun j hj hr =>
    hj (Charge.regular_of_record hν (by norm_num) hr)⟩

theorem mass_step (hν : IsFreeBoundaryState β ν) :
    ∃ C : ℝ, ∀ j : ℕ,
      dyadicLog (Charge.mass ν) (j+1) ≤ dyadicLog (Charge.mass ν) j + C := by
  refine ⟨Real.logb 2 1001,fun j => ?_⟩
  have h := Charge.mass_doubling hν (2^j)
  rw [← pow_succ'] at h
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (Charge.mass_pos hν _) h
  rw [Real.logb_mul (by norm_num) (Charge.mass_pos hν _).ne'] at hl
  unfold dyadicLog
  linarith only [hl]

/-- The second harmonic is at most twice the squared two-point function, by
positivity of the four-point deficit at a doubled pair. -/
theorem kernel_le_square (hν : IsFreeBoundaryState β ν) (x : Site) :
    Charge.kernel ν x ≤ 2 * twoPoint ν x ^ 2 := by
  have ht : 0 ≤ Bridge.deficit ν x x 0 0 := by
    rw [free_unique hν Threshold.free_boundary]
    exact Bridge.deficit_nonneg Threshold.beta_pos.le x x 0 0
  have he : Bridge.fourPoint ν x x 0 0 = Charge.kernel ν x := by
    simp only [Bridge.fourPoint,Charge.kernel,sq,div_mul_div_comm]
  rw [Bridge.deficit,he,zero_sub,← Threshold.twoPoint_eq,Threshold.twoPoint_neg hν] at ht
  linarith only [ht]

/-- Only the shells inside the outer radius enter. -/
theorem mass_shell (hν : IsFreeBoundaryState β ν) (n : ℕ) :
    Charge.mass ν (2^n) ≤ 27 + 250 * Critical.pointDecayConstant^2 *
      ∑ i ∈ Finset.range n, (boxSum ν (2^i))^2 / ((2:ℝ)^i)^3 := by
  let D := Critical.pointDecayConstant
  have hD : 0 < D := Critical.pointDecayConstant_pos
  change _ ≤ 27 + 250 * D^2 * _
  induction n with
  | zero =>
    have h := Charge.mass_le_card hν 1
    rw [Pressure.box_card] at h
    simpa using h.trans_eq (by norm_num)
  | succ n ih =>
    have hs := Finset.sum_sdiff (f := Charge.kernel ν)
      (Critical.Cut.box_subset (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)))
    change _ + Charge.mass ν (2^n) = Charge.mass ν (2^(n+1)) at hs
    have ha := Threshold.axial_upper hν (r := 2^n) (by positivity)
    rw [Nat.cast_pow,Nat.cast_two] at ha
    have hpoint (x : Site) (hx : x ∈ box (2^(n+1)) \ box (2^n)) :
        Charge.kernel ν x ≤ 2 * (D * boxSum ν (2^n) / ((2:ℝ)^n)^3)^2 := by
      refine (kernel_le_square hν x).trans ?_
      have hu := (Threshold.twoPoint_le_axial_of_notMem hν (Finset.mem_sdiff.mp hx).2).trans ha
      have hz := Threshold.twoPoint_nonneg hν x
      gcongr
    have hcard : ((box (2^(n+1))).card : ℝ) ≤ 125 * ((2:ℝ)^n)^3 := by
      have hp : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
      rw [Pressure.box_card,show (125:ℝ) = 5^3 by norm_num,← mul_pow]
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by rw [pow_succ]; linarith only [hp]) 3
    have hshell : ∑ x ∈ box (2^(n+1)) \ box (2^n), Charge.kernel ν x ≤
        250*D^2 * ((boxSum ν (2^n))^2 / ((2:ℝ)^n)^3) := by
      refine (Finset.sum_le_card_nsmul _ _ _ hpoint).trans ?_
      rw [nsmul_eq_mul]
      calc
        _ ≤ 125 * ((2:ℝ)^n)^3 * (2 * (D * boxSum ν (2^n) / ((2:ℝ)^n)^3)^2) := by
          gcongr
          exact (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hcard
        _ = _ := by field_simp; ring
    rw [Finset.sum_range_succ,mul_add]
    linarith only [hs,ih,hshell]

theorem mass_square (hν : IsFreeBoundaryState β ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Charge.mass ν (2^n) ≤
      C * ∑ i ∈ Finset.range (n+1), (boxSum ν (2^i))^2 / ((2:ℝ)^i)^3 := by
  let t (i : ℕ) : ℝ := (boxSum ν (2^i))^2 / ((2:ℝ)^i)^3
  have ht (i : ℕ) : 0 ≤ t i := by unfold t; positivity
  refine ⟨27 + 250 * Critical.pointDecayConstant^2,by positivity,fun n => ?_⟩
  have h₀ : 1 ≤ t 0 := by
    have hx := Threshold.one_le_boxSum hν 1
    simpa [t] using one_le_pow₀ (n := 2) hx
  have h₁ : t 0 ≤ ∑ i ∈ Finset.range (n+1), t i :=
    Finset.single_le_sum (fun i _ => ht i) (Finset.mem_range.mpr (Nat.succ_pos n))
  have h₂ : ∑ i ∈ Finset.range n, t i ≤ ∑ i ∈ Finset.range (n+1), t i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n)) fun i _ _ => ht i
  have h₃ := mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ 250 * Critical.pointDecayConstant^2)
  have h := mass_shell hν n
  change _ ≤ _ * ∑ i ∈ Finset.range (n+1), t i
  change _ ≤ 27 + 250 * Critical.pointDecayConstant^2 * ∑ i ∈ Finset.range n, t i at h
  linarith only [h,h₀,h₁,h₃]

/-- A power saving in the mass lowers the visit coefficient below the
quadratic rate. The logarithm in the residence bound costs half the saving. -/
theorem visit_upper (hν : IsFreeBoundaryState β ν) (hP : Bridge.Arm.IsVisit β P)
    (h : ∃ τ : ℝ, 0 < τ ∧ ∃ C : ℝ, ∀ n : ℕ,
      dyadicLog (Charge.mass ν) n ≤ (1-τ) * n + C) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      visitLog ν P n ≤ (2-σ) * n - dyadicLog (boxSum ν) n + C := by
  obtain ⟨τ,hτ,K,hK⟩ := h
  obtain ⟨A,hA,ha⟩ := Residence.axial_square_bound hν hP
  obtain ⟨B,hB⟩ := Residence.logb_succ_bound (show 0 < τ/4 by positivity)
  refine ⟨τ/4,by positivity,(Real.logb 2 A + 2*B + K)/2,Eventually.of_forall fun n => ?_⟩
  have hp := hP.pos (Pi.single 0 (↑(2^n : ℕ) : ℤ))
  have hx : 0 < Residence.axialSquare P n := mul_pos (by positivity) (sq_pos_of_pos hp)
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hx (ha n)
  rw [Residence.axialSquare,Real.logb_mul (by positivity) (by positivity),Budget.logb_two_pow,
    Real.logb_pow,Real.logb_mul (by positivity) (Charge.mass_pos hν _).ne',
    Real.logb_mul hA.ne' (by positivity),Real.logb_pow,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_ofNat] at hl
  have hy := hK n
  rw [ArmLoss.visitLog_eq_point hν hp.ne']
  unfold ArmLoss.pointLog
  unfold dyadicLog at hy
  linarith only [hl,hB n,hy]

/-- A power saving in the dyadic box sums gives a strict power for the
two-point function at every site and for the box sum at every radius. -/
theorem dyadic_decay (hν : IsFreeBoundaryState β ν)
    (h : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ n : ℕ,
      dyadicLog (boxSum ν) n ≤ (2-c) * n + C) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
      (∀ z : Site, spinTwoPoint ν z ≤ C * (1 + dist z 0) ^ (-1-ε)) ∧
      ∀ R : ℕ, 0 < R → Critical.susceptibility ν R ≤ C * (R:ℝ) ^ (2-ε) := by
  obtain ⟨c,hc,K,hK⟩ := h
  let ε := min c 1
  have he : 0 < ε := lt_min hc zero_lt_one
  have he' : ε ≤ 1 := min_le_right c 1
  let A := (2:ℝ)^(K + (2-ε))
  have hA : 0 < A := by unfold A; positivity
  have hX (R : ℕ) (hR : 0 < R) : boxSum ν R ≤ A * (R:ℝ)^(2-ε) := by
    have hl := Budget.logb_div_le_dyadicLog_clog (Threshold.boxSum_pos hν)
      (Threshold.boxSum_mono hν) (show 0 ≤ 2-ε by linarith only [he']) hR
    have hn := mul_nonneg (sub_nonneg.mpr (min_le_left c 1 : ε ≤ c))
      (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 R))
    have hb := hl.trans (show _ ≤ K + (2-ε) by linarith only [hK (Nat.clog 2 R),hn])
    rw [Real.logb_le_iff_le_rpow (by norm_num)
      (div_pos (Threshold.boxSum_pos hν R) (by positivity)),div_le_iff₀ (by positivity)] at hb
    exact hb
  let D := Critical.pointDecayConstant
  have hD : 1 ≤ D := by norm_num [D,Critical.pointDecayConstant]
  let B := 1 + A + D * A * 2^(1+ε)
  have hB : 1 + A ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨ε,he,B,by positivity,fun z => ?_,fun R hR => ?_⟩
  · obtain ⟨L,hL⟩ := Scalar.exists_distance z
    rw [hL]
    rcases Nat.eq_zero_or_pos L with rfl | hl
    · rw [Nat.cast_zero,add_zero,Real.one_rpow,mul_one]
      exact ((le_abs_self _).trans (abs_spinTwoPoint_le_one ν z)).trans
        (le_trans (by linarith only [hA]) hB)
    obtain ⟨hr,hs,_⟩ := Threshold.reflected hν
    have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
    have hl₀ : (0:ℝ) < L := by linarith only [hl']
    have hg := Critical.spinTwoPoint_decay hr hs (Threshold.twoPoint_nonneg hν) hl hL.ge
    have hpow : (L:ℝ)^(2-ε) / (L:ℝ)^3 = (L:ℝ)^(-1-ε) := by
      rw [← Real.rpow_natCast,← Real.rpow_sub hl₀]
      congr 1
      push_cast
      ring
    have hd : (L:ℝ)^(-1-ε) ≤ 2^(1+ε) * (1+(L:ℝ))^(-1-ε) := by
      have hm := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1+(L:ℝ))/2)
        (show (1+(L:ℝ))/2 ≤ L by linarith only [hl']) (by linarith only [he] : -1-ε ≤ 0)
      refine hm.trans_eq ?_
      rw [Real.div_rpow (by positivity) (by norm_num),show -1-ε = -(1+ε) by ring,
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul,mul_comm]
    calc
      _ ≤ D * boxSum ν L / (L:ℝ)^3 := hg
      _ ≤ D * (A * (L:ℝ)^(2-ε)) / (L:ℝ)^3 := by gcongr; exact hX L hl
      _ = D * A * (L:ℝ)^(-1-ε) := by rw [← hpow]; ring
      _ ≤ D * A * (2^(1+ε) * (1+(L:ℝ))^(-1-ε)) := by gcongr
      _ = D * A * 2^(1+ε) * (1+(L:ℝ))^(-1-ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (by positivity)
  · exact (hX R hR).trans (mul_le_mul_of_nonneg_right
      (le_trans (by linarith only) hB) (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar
end
