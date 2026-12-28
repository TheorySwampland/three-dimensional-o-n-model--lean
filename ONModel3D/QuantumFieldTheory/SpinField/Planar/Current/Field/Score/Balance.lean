module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Same

@[expose] public section

/-! A comparison for a two-leg insertion in each layer and for a
four-leg insertion in the difference layer. The error in the latter
is localized at the four ends of the marked open strands. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score

open StatisticalMechanics
open Susceptibility.Average (Rotor)
open Pair Pair.Tape
open scoped Classical BigOperators

set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {R : Rotor V E}
  {n : E ⊕ V → ℕ} {k l : V → ℕ} {P Q : Stitch (At R n)}

theorem zero_reward (e : Marks (At R n) P k) [IsEmpty (pin up e).Solution] :
    reward up e = 0 := by
  rw [reward,pinned_count,Fintype.card_eq_zero,Nat.cast_zero,zero_mul,zero_div]

theorem readout_pins (ω : Draw R) :
    readout k l up up second ω =
    ∑ e : Marks (At R ω.1) ω.2.1 k, ∑ d : Marks (At R ω.1) ω.2.2 l,
      reward up e * reward up d * pairs (pin up e) (pin up d) := by
  simp only [readout,paired,weighted,Finset.expect_sum_comm,Finset.mul_sum,← Finset.mul_expect,
    pairs,mul_assoc]

def scalar (x : V) : V → ℕ := Pi.single x 1

omit [Fintype E] in
theorem scalar_sum (x : V) : (∑ y, scalar x y) = 1 := by
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · exact Pi.single_eq_same _ _
  intro y _ hy
  exact Pi.single_eq_of_ne hy _

def across (ω : Draw R) (x : V) :=
  ratio (scalar x) up ω.2.1 * ratio (scalar x) up ω.2.2

theorem across_nonneg (ω : Draw R) (x : V) : 0 ≤ across ω x :=
  mul_nonneg (ratio_nonneg ..) (ratio_nonneg ..)

set_option maxHeartbeats 600000 in
theorem two_singletons (ω : Draw R) (x : V) :
    readout (scalar x) (scalar x) up up second ω ≤ across ω x * shared ω := by
  rw [readout_pins,across,ratio_sum,ratio_sum,Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum (fun e _ => ?_)
  refine Finset.sum_le_sum (fun d _ => ?_)
  rcases isEmpty_or_nonempty (pin up e).Solution with he|he
  · simp only [zero_reward e,zero_mul,le_rfl]
  rcases isEmpty_or_nonempty (pin up d).Solution with hd|hd
  · simp only [zero_reward d,mul_zero,zero_mul,le_rfl]
  refine mul_le_mul_of_nonneg_left (pair_single ?_ ?_)
    (mul_nonneg (reward_nonneg ..) (reward_nonneg ..))
  · exact (used_le up e).trans_eq (scalar_sum x)
  exact (used_le up d).trans_eq (scalar_sum x)

def payment (k : V → ℕ) (ω : Draw R) :=
  ∑ d : Marks (At R ω.1) ω.2.2 k, reward up d * contact (pin up d) ω.2.1

theorem payment_nonneg (k : V → ℕ) (ω : Draw R) : 0 ≤ payment k ω :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (reward_nonneg ..)
    (Finset.sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl)

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem vacant (e : Marks (At R n) P 0) (a : End n) : ¬active (pin up e) a := by
  intro he
  obtain ⟨i,_⟩ := (touched_iff up e _).mp he
  exact Fin.elim0 i.2

set_option maxHeartbeats 600000 in
theorem one_layer (ω : Draw R) :
    ratio k up ω.2.2 * shared ω ≤ readout 0 k up up second ω + payment k ω := by
  have ht :
      ratio 0 up ω.2.1 * (ratio k up ω.2.2 * shared ω) ≤ readout 0 k up up second ω +
        ratio 0 up ω.2.1 * payment k ω := by
    rw [readout_pins,← mul_assoc,payment,ratio_sum,ratio_sum,Finset.sum_mul_sum,
      Finset.sum_mul_sum]
    simp only [Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun e _ => ?_)
    refine Finset.sum_le_sum (fun d _ => ?_)
    rcases isEmpty_or_nonempty (pin up e).Solution with he|he
    · simp only [zero_reward e,zero_mul,add_zero,le_rfl]
    rcases isEmpty_or_nonempty (pin up d).Solution with hd|hd
    · simp only [zero_reward d,mul_zero,zero_mul,add_zero,le_rfl]
    rw [← mul_assoc,← mul_add,pairs_comm,shared,common_comm]
    exact mul_le_mul_of_nonneg_left (pair_contact (vacant e))
      (mul_nonneg (reward_nonneg ..) (reward_nonneg ..))
  rwa [ratio_zero,one_mul,one_mul] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score
end

/-! Combine the two second-order coefficients. The terms involving
the second derivative cancel and the remaining square is the
physical response of the second harmonic to the field. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score

open MeasureTheory StatisticalMechanics PhaseDiagram XY
open XY.Current (integerCharge integerCharge_neg)
open Susceptibility.Average (Rotor)
open Pair (source)
open Pair.Tape (width one Draw law)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

def word (x : V) : Charge V := evaluation x ^ 2

omit [DecidableEq V] in
theorem power_inv (p : Charge V) (k : ℕ) : readPower R p⁻¹ k = readPower R p k := by
  unfold readPower
  refine congrArg _ (funext fun σ => ?_)
  change re ((p (points V σ))⁻¹) * _ = _
  rw [← one_div,real_div,show re 1 = 1 from rfl,show im 1 = 0 from rfl,
    one_mul,zero_mul,add_zero]

def slope (x : V) := readPower R (word x) 1 - R.moment x 2 * readPower R 1 1

def fixed (x : V) (ω : Draw R) := readout 0 (width (one x)) up up second ω

def divided (x : V) (ω : Draw R) := readout (scalar x) (scalar x) up up second ω

omit [Fintype V] [Fintype E] in
theorem scalar_at (x y : V) : source (scalar x y) true = Pair.Tape.second x y := by
  by_cases he : y = x <;> simp [source,scalar,Pair.Tape.second,he]

theorem fixed_integral (x : V) :
    Integrable (fixed R x) (law R) ∧
      (∫ ω, fixed R x ω ∂law R) = secondValue R (word x) (word x)⁻¹ := by
  let A := Pair.Tape.second x
  have hk : A + -A = fun y => source 0 (up y) := by
    funext y
    simp [source]
  have hl : A - -A = fun y => source (width (one x) y) (up y) := by
    funext y
    rw [Pi.sub_apply,Pi.neg_apply,up,Pair.Tape.at_one]
    unfold A
    ring
  have h := readout_integral A (-A) (R := R) (k := 0) (l := width (one x))
    (b := up) (c := up) hk hl second (second_sum R (integerCharge A) (integerCharge (-A)))
  rw [integerCharge_neg,show integerCharge A = word x from Pair.Tape.character_second x] at h
  exact h

theorem divided_integral (x : V) :
    Integrable (divided R x) (law R) ∧
      (∫ ω, divided R x ω ∂law R) = secondValue R (word x) 1 := by
  let A := Pair.Tape.second x
  have ht : A = fun y => source (scalar x y) (up y) := funext fun y => (scalar_at x y).symm
  have hk : A+0 = fun y => source (scalar x y) (up y) := (add_zero A).trans ht
  have hl : A-0 = fun y => source (scalar x y) (up y) := (sub_zero A).trans ht
  have h := readout_integral A 0 (R := R) (k := scalar x) (l := scalar x)
    (b := up) (c := up) hk hl second (second_sum R (integerCharge A) (integerCharge 0))
  rw [show integerCharge (0 : V → ℤ) = 1 by simp [integerCharge],
    show integerCharge A = word x from Pair.Tape.character_second x] at h
  exact h

theorem cancel (x : V) :
    (∫ ω, fixed R x ω ∂law R) -
      2 * R.moment x 2 * (∫ ω, divided R x ω ∂law R) +
      R.moment x 2 ^ 2 * (∫ ω, shared ω ∂law R) = -slope R x ^ 2 := by
  rw [(fixed_integral R x).2,(divided_integral R x).2,(shared_mean R).2]
  simp only [secondValue,two,power_inv,power_one]
  simp only [power_zero,slope,word,Rotor.moment]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score
end

/-! Translation invariance of the uniform direction on a cube. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score

open StatisticalMechanics LeeYang
open PhaseDiagram (torusShift)
open PhaseDiagram.Threshold (Side Cube project)
open PhaseDiagram.XY (points re real_mul)
open Susceptibility.Average (Rotor)
open FixedCenter.Large.Response (tilt continuous_tilt mean_shift)
open FixedCenter.Large.Plane (re_points im_points)
open LayerBridge.Capacity (mean_const_mul)
open Critical.Activation (total continuous_total)
open NonGaussian (betaChi)

variable {L : Side} {h : ℝ}

private theorem total_shift (x : Cube L) (σ : Cube L → Spin 2) :
    total 0 (torusShift x σ) = total 0 σ :=
  Equiv.sum_comp (Equiv.addLeft x) (fun y => (σ y).val 0)

theorem word_real {V : Type} (x : V) (σ : V → Spin 2) :
    re (word x (points V σ)) = Field.second x σ := by
  change re (points V σ x ^ 2) = _
  rw [sq,real_mul,re_points,im_points,Field.second,Susceptibility.Probe.charge_pair]

private theorem mixed_shift (x : Cube L) :
    mean (tilt betaChi (project L) 0 h) (fun σ => Field.second x σ * total 0 σ) =
      mean (tilt betaChi (project L) 0 h) (fun σ => Field.second 0 σ * total 0 σ) := by
  have ht := mean_shift betaChi (project L) 0 h
    ((continuous_second (0 : Cube L)).fun_mul (continuous_total 0 (Cube L))) x
  simpa only [total_shift,Field.second,Susceptibility.Probe.charge_pair,torusShift,add_zero]
    using ht

theorem periodic_slope (hh : 0 ≤ h) (x : Cube L) :
    slope (rotor L hh) x = h * ∑ z, periodicResponse L h z := by
  have ht : covariance (tilt betaChi (project L) 0 h) (Field.second 0) (total 0) =
      ∑ z, periodicResponse L h z := by
    rw [show total (0 : Fin (2 : ℕ+)) (T := Cube L) =
        LeeYang.projection (fun _ => 1) 0 from
          funext fun σ => FixedCenter.Large.Response.total_eq 0 σ,
      Stiffness.Slab.covariance_sum (continuous_tilt ..) (continuous_second _)]
    simp only [one_mul]
    rfl
  have he : readPower (rotor L hh) (word x) 1 =
      h * mean (tilt betaChi (project L) 0 h) (fun σ => Field.second x σ * total 0 σ) := by
    simp only [readPower,word_real,rotor_spin,probe,pow_one]
    rw [← mean_const_mul]
    exact congrArg _ (funext fun _ => mul_left_comm ..)
  rw [slope,he,mixed_shift,unmarked,Trail.periodic_moment,← second_mean,← ht,covariance]
  simp only [pow_one]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score
end
