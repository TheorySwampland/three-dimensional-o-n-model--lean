module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Combine the diagonal saving with arbitrary decay for the repeated difference. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Detect
open Detect (gibbsAverage freeCube prediction)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd (sparse sparse_apply count count_pos count_one
  count_eq reach cell cell_inside cell_separated)
open Stress.Fixed.Construction.Displacement.Posterior (Local)
open Detect.Displacement.Posterior (normMoment normMoment_nonneg Costs)
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift shift_zero shift_sub)

variable {β : ℝ}

private theorem balance {d r m F R : ℕ}
    (hd : 1 ≤ d) (hF : 64*m+64 ≤ F) (hR : 2*(F*(d*r)) ≤ R) :
    2*r ≤ R ∧ m * reach d r + reach d r ≤ R := by
  have hz := Nat.le_mul_of_pos_left r hd
  have hl := Nat.le_mul_of_pos_left (d*r) (by omega : 0 < F)
  have hw : m * reach d r + reach d r = (64*m+64)*(d*r) := by rw [reach_eq]; ring
  rw [hw]
  have := Nat.mul_le_mul_right (d*r) hF
  omega

theorem budget {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ∃ (b F : ℕ) (B C : ℝ), 2 ≤ b ∧ 1 ≤ F ∧ 0 < B ∧ 0 < C ∧
      ∀ β ν, Row β ν → ∀ d r R : ℕ, 1 ≤ d → b ≤ r → 2*(F*(d*r)) ≤ R →
      ∀ X : Observable, Continuous X → DependsOn X (box r : Set Site) →
      ∀ H : ℝ, 0 ≤ H → normMoment β r (k+1) X ≤ H^(k+1) →
        high β (k+1) X R ^ (k+1) ≤ C * H^(k+1) ∧
        ∀ δ : ℝ, 0 < δ → 1 ≤ δ * count d^k → ((d*r:ℕ):ℝ)^m ≤ δ * (R:ℝ)^m →
        count d^(3*k) * normMoment β r 1 X ≤ H →
        high β (k+1) X R ^ (k+1) ≤ B*δ*H^(k+1) := by
  obtain ⟨b₀,F₀,D,hb₀,hF₀,hD,he⟩ := power (show 2 ≤ k+1 by omega) m
  obtain ⟨b₁,C,A,h⟩ := Detect.Displacement.Posterior.costs Current.bounded_twist
  let B := 2^(k+1) * (2^(k+1)*(loss (k+1) m * (C+C^2)+D)+C)
  have hC := (h NonGaussian.betaChi ⟨NonGaussian.Threshold.betaChi_pos,le_rfl⟩).pos
  have hl := loss_pos (k+1) m
  refine ⟨max b₀ b₁,F₀+64,B,C,hb₀.trans (le_max_left ..),by omega,?_,hC,?_⟩
  · unfold B; positivity
  intro β ν hν d r R hd hr hR X hX hdX H hH hm
  have hc := h β inferInstance
  obtain ⟨hr₀,hr₁⟩ := max_le_iff.mp hr
  obtain ⟨hR₀,hR₁⟩ := balance hd (by omega : 64*m+64 ≤ F₀+64) hR
  have hh := (outer_moment hc hr₁ hR₀ hX hdX (Nat.succ_pos k)).trans
    (mul_le_mul_of_nonneg_left hm hC.le)
  refine ⟨hh,?_⟩
  intro δ hδ hcount hratio hu
  rcases hH.eq_or_lt with h₀ | hH
  · simpa only [← h₀,zero_pow (Nat.succ_ne_zero _),mul_zero] using hh
  let T := count d^2*H
  have hT : 0 < T := by have := count_pos d; unfold T; positivity
  let Y := tail T X
  have hY : Continuous Y := tail_continuous T hX
  have hY' : DependsOn Y (box r : Set Site) := tail_depends _ hdX
  have hYp := (tail_moment β r (k+1) hT.le hX).trans hm
  have hs := low_bound hc hr₁ hR₀ hX hdX hH hu hcount
  have hj := rest_bound hc hr₁ hR₀ hX hdX hR₁ hH hm hcount
  have hR' := (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_right (d*r) (Nat.le_add_right F₀ 64))).trans hR
  have hh₁ := he β ν hν d r R hd hr₀ hR' Y hY hY'
  have hh₂ : high β (k+1) (diff d r m Y) R ^ (k+1) ≤ D*δ*H^(k+1) := by
    have hpos : 0 < R := by omega
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (R:ℝ)^m)
    refine hh₁.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hratio hD.le)
      hYp (normMoment_nonneg ..) (by positivity)).trans_eq ?_)
    ring
  refine (high_split β k R hX (low_continuous T hX)).trans ?_
  have hv := (high_split β k R hY (diff_continuous d r m hY)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hj hh₂) (by positivity))
  refine (mul_le_mul_of_nonneg_left (add_le_add hv hs) (by positivity)).trans_eq ?_
  unfold B
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment
