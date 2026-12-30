module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Energy
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The feedback is an admissible reverse source at a fixed cost in
the fourth moment of the forward potential. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open UniqueCFT.Report (Law)
open scoped Classical
open NonGaussian Real
open Chain.Scale.Report (distance_le_one)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N s : ℕ} {K : Channel (width r) A} {κ : ℝ} {q : ℕ → Letters A}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)

include hq in
private theorem one_interval {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {j t L₀ : ℕ} {ε : ℝ} (ht : 0 < t)
    (h : Temporal.Realized ν hc (q j) ε L₀ t) (hj : K.push (q j) = q (j+1)) :
    Interval ν hc κ ε L₀ 1 1 1 1 (fun i => q (j+i)) (fun i => q (j+i)) := by
  refine ⟨fun i => hq _,fun i => hq _,fun i hi => ?_,fun i _ => distance_le_one _ _ _ _,
    ⟨h.1,fun i hi => h.2 i (by omega)⟩,fun i hi => ?_⟩
  · have : i = 0 := by omega
    subst i
    exact ⟨hj,hj⟩
  have : i = 0 := by omega
  subst i
  exact h.2 0 ht

theorem feedback_cost {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ r : ℕ, ∀ d > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {s n j : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {κ ε : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ),
      (0:Site) ∉ K.cell → 0 < r → ε ≤ η → j < n →
      Temporal.Realized ν hc (q j) ε L₀ (n-j) → K.push (q j) = q (j+1) →
      Homogeneous (q j) → 4 ≤ s →
      ∀ {Y : ∀ i, Hilbert (q i)} {R : ℝ}, 0 < R → Source.Bound (q j) 2 d R (Y j) →
        Cost (q j) 2 4 (C*R) (feedback hc hκ hq s Y j) := by
  obtain ⟨η,hη,L₀,h⟩ := Feedback.energy_bound hν
  obtain ⟨ω,_,h⟩ := h 2 le_rfl
  refine ⟨η,hη,L₀,fun r d hd => ?_⟩
  obtain ⟨C,hC,h⟩ := h r
  obtain ⟨P,hP,hp⟩ := Decays.weighted (half_pos hd)
  let H := 16*(2*(width r:ℝ))^3
  have hH : 0 ≤ H := by unfold H; positivity
  have hf := Source.factor_pos hd
  refine ⟨(C*P+H)*Source.factor d,by positivity,?_⟩
  intro A _ _ _ _ s n j K q κ ε hK hκ hq ho hr hε hj hreal hstep hh hs Y R hR hY
  let hq' := positive (hq j) hκ
  let w := canon hq' (Y j)
  have hw : Decays (q j) 4 (d/2) (Source.factor d*R) w := hY.canonical hq' (by decide) hd
  refine ⟨feedback_one _ _ _ _ _ _,fun N hn f => ?_⟩
  have ht := normAt_nonneg (q j) 2 f
  rcases le_or_gt (2*N) s with hN|hN
  · refine test_unit hq' ((feedback hK hκ hq s Y j).comp (lift hn)) ?_ f
    intro g hg
    have hI := one_interval hK hq (show 0 < n-j by omega) hreal hstep
    have he := h hK hκ hI hn g ho hr hε (show 0 < 1 by decide) hN (Nat.zero_le _) hs
      (unit_moment hq' hg) hh w
    rw [Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero,mul_one] at he
    refine he.trans ((mul_le_mul_of_nonneg_left (hp hw _) (by positivity :
      0 ≤ C*(1+(N:ℝ))^4)).trans ?_)
    calc
      _ = C*P*Source.factor d*R*(1+N)^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hH) hf.le) hR.le) (by positivity)
  · refine (large_pairing hK hq' hh (half_pos hd) (mul_pos hf hR) hw hn hN f).trans ?_
    calc
      _ = H*Source.factor d*R*(1+N)^4*normAt (q j) 2 f := by unfold H; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (mul_nonneg hC.le hP.le)) hf.le) hR.le) (by positivity)) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse
