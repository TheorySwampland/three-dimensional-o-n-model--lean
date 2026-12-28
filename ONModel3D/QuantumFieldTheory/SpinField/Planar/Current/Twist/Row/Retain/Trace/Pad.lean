module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Trace.Convert

/-! The same-sign triangle compares the visit at a site with its
own pad to the total visit in its ring. The two factors of two
in the local comparisons are uniform over all remaining radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Chain Relative
open Relative.Probe (frame)
open Relative.Weak (Spaced)
open Threshold (axial)
open StatisticalMechanics.PhaseDiagram XY
open scoped ENNReal

open Adaptive (mem_box_of_norm local_row around)
open Adaptive (fourPoint_sign)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem near_pad (hν : IsFreeBoundaryState betaChi ν) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Arrival} {v : ℕ} {r : S.I → ℝ} (_ : Indexed S)
      (_ : Comparable ν S v) {x u : S.I}
      {f : Site → Site} {i : ℕ}, 0 ≤ r → r ≤ S.q → S.q ≤ 1 → x ∈ S.panel v →
      ring S i x ⊆ S.panel v → f (S.loc x) ∈ frame S.o v → ‖f (S.loc x) - (S.loc x)‖ = (2:ℝ)^i →
      1/8 ≤ Real.sqrt (r x) →
      around S.graph (ring S i) r x * (Real.sqrt (r u) * (state S r).visit (S.loc x) (S.loc u) (f (S.loc x))) ≤
        16 * axial ν (2^i) * ∑ z ∈ ring S i x, pairResponse S.graph r u z x +
          16 * C * NearLeg.width ν ρ i * ((2:ℝ)^i)^3 * Threshold.boxDensity ν (2^i) * response S.graph r u x := by
  obtain ⟨C,hC,hrow⟩ := local_row hν hρ hρ'
  refine ⟨C,hC,?_⟩
  intro S v r h0 hcmp x u f i hr0 hrq hq1 hp hring hf hn hx
  have hr1 := hrq.trans hq1
  set J := state S r
  have hu := Real.sqrt_nonneg (r u)
  have hxv := Real.sqrt_nonneg (r x)
  have hpad : J.pair (S.loc x) (f (S.loc x)) ≤ 2 * axial ν (2^i) :=
    pair_far hν hcmp hrq (Arrival.mem_panel.mp hp) hf (by rw [norm_sub_rev,hn]; push_cast; rfl)
  have hterm (z : S.I) (hz : z ∈ ring S i x) :
      response S.graph r x z * (Real.sqrt (r u) * J.visit (S.loc x) (S.loc u) (f (S.loc x))) ≤
        16 * axial ν (2^i) * pairResponse S.graph r u z x +
          Real.sqrt (r x) * Real.sqrt (r z) * J.visit (S.loc x) (f (S.loc x)) (S.loc z) *
            (Real.sqrt (r u) * J.pair (S.loc x) (S.loc u)) := by
    have ht := triangle J (S.loc x) (S.loc u) (f (S.loc x)) (S.loc z)
    have hz0 := Real.sqrt_nonneg (r z)
    have hc : 0 ≤ Real.sqrt (r u) * (Real.sqrt (r x) * Real.sqrt (r z)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left ht hc
    have hv0 := J.nonneg (evaluation (S.loc x) ^ 2 / (evaluation (S.loc u) * evaluation (S.loc z)))
    have hvz : Real.sqrt (r u) * (Real.sqrt (r x) * Real.sqrt (r z)) * J.visit (S.loc x) (S.loc u) (S.loc z) ≤
        8 * pairResponse S.graph r u z x := by
      have e : Real.sqrt (r x) * Real.sqrt (r x) = r x := Real.mul_self_sqrt (hr0 x)
      have hk : 0 ≤ Real.sqrt (r u) * Real.sqrt (r z) * Real.sqrt (r x) * J.visit (S.loc x) (S.loc u) (S.loc z) :=
        mul_nonneg (by positivity) hv0
      calc Real.sqrt (r u) * (Real.sqrt (r x) * Real.sqrt (r z)) * J.visit (S.loc x) (S.loc u) (S.loc z)
          = (Real.sqrt (r u) * Real.sqrt (r z) * Real.sqrt (r x) * J.visit (S.loc x) (S.loc u) (S.loc z)) * 1 := by
            ring
        _ ≤ (Real.sqrt (r u) * Real.sqrt (r z) * Real.sqrt (r x) * J.visit (S.loc x) (S.loc u) (S.loc z)) *
              (8 * Real.sqrt (r x)) := mul_le_mul_of_nonneg_left (by linarith only [hx]) hk
        _ = 8 * (Real.sqrt (r u) * Real.sqrt (r z) * (Real.sqrt (r x) * Real.sqrt (r x)) *
              J.visit (S.loc x) (S.loc u) (S.loc z)) := by ring
        _ = 8 * pairResponse S.graph r u z x := by
            rw [e,pairResponse_state h0]
    rw [response_state h0]
    have hp0 := J.nonneg (evaluation (S.loc x) / evaluation (S.loc z))
    calc Real.sqrt (r x) * Real.sqrt (r z) * J.pair (S.loc x) (S.loc z) *
          (Real.sqrt (r u) * J.visit (S.loc x) (S.loc u) (f (S.loc x)))
        = Real.sqrt (r u) * (Real.sqrt (r x) * Real.sqrt (r z)) *
            (J.visit (S.loc x) (S.loc u) (f (S.loc x)) * J.pair (S.loc x) (S.loc z)) := by ring
      _ ≤ Real.sqrt (r u) * (Real.sqrt (r x) * Real.sqrt (r z)) *
            (J.visit (S.loc x) (S.loc u) (S.loc z) * J.pair (S.loc x) (f (S.loc x)) +
              J.visit (S.loc x) (f (S.loc x)) (S.loc z) * J.pair (S.loc x) (S.loc u)) := h1
      _ = Real.sqrt (r u) * (Real.sqrt (r x) * Real.sqrt (r z)) * J.visit (S.loc x) (S.loc u) (S.loc z) *
              J.pair (S.loc x) (f (S.loc x)) +
            Real.sqrt (r x) * Real.sqrt (r z) * J.visit (S.loc x) (f (S.loc x)) (S.loc z) *
              (Real.sqrt (r u) * J.pair (S.loc x) (S.loc u)) := by ring
      _ ≤ 8 * pairResponse S.graph r u z x * (2 * axial ν (2^i)) +
            Real.sqrt (r x) * Real.sqrt (r z) * J.visit (S.loc x) (f (S.loc x)) (S.loc z) *
              (Real.sqrt (r u) * J.pair (S.loc x) (S.loc u)) := by
          refine add_le_add (mul_le_mul hvz hpad (J.nonneg _) ?_) le_rfl
          exact mul_nonneg (by norm_num) (pairResponse_nonneg _ hr0 _ _ _)
      _ = _ := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at hsum
  have hrow' := hrow i (S.loc x) (f (S.loc x)) (le_of_eq hn.symm) (by rw [hn]; linarith only [pow_pos (two_pos (α := ℝ)) i])
  have hsub : ∑ z ∈ ring S i x, Real.sqrt (r x) * Real.sqrt (r z) * J.visit (S.loc x) (f (S.loc x)) (S.loc z) ≤
      2 * ∑ y ∈ (box (2*2^i)).image (fun y => S.loc x + y), Bridge.fourPoint ν (S.loc x) (S.loc x) (f (S.loc x)) y := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum_of_injOn S.loc h0.injective.injOn ?_ ?_
      (fun _ _ _ => mul_nonneg zero_le_two (fourPoint_sign hν _ _ _))
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_image.mpr ⟨S.loc z-S.loc x,mem_box_of_norm ?_,by simp⟩
      push_cast
      exact (mem_ring.mp hz).2
    intro z hz
    have hv := hcmp.visit hrq _ (Arrival.mem_panel.mp hp) _ hf _ (Arrival.mem_panel.mp (hring hz))
    have h₁ : Real.sqrt (r z) ≤ 1 := Real.sqrt_le_one.mpr (hr1 z)
    have h₂ : Real.sqrt (r x) ≤ 1 := Real.sqrt_le_one.mpr (hr1 x)
    exact (mul_le_of_le_one_left (J.nonneg _) ((mul_le_of_le_one_left (Real.sqrt_nonneg _) h₂).trans h₁)).trans hv
  have hpu := pair_response_le h0 (u := u) hx (r := r)
  have hpu0 : 0 ≤ Real.sqrt (r u) * J.pair (S.loc x) (S.loc u) :=
    mul_nonneg hu (J.nonneg (evaluation (S.loc x) / evaluation (S.loc u)))
  have hS0 : 0 ≤ ∑ z ∈ ring S i x, Real.sqrt (r x) * Real.sqrt (r z) * J.visit (S.loc x) (f (S.loc x)) (S.loc z) :=
    Finset.sum_nonneg fun z _ => mul_nonneg (by positivity)
      (J.nonneg (evaluation (S.loc x) ^ 2 / (evaluation (f (S.loc x)) * evaluation (S.loc z))))
  have hcw : 0 ≤ C * NearLeg.width ν ρ i * ((2:ℝ)^i)^3 * Threshold.boxDensity ν (2^i) :=
    (Finset.sum_nonneg fun y _ => fourPoint_sign hν _ _ _).trans hrow'
  refine (le_of_eq ?_).trans (hsum.trans ?_)
  · unfold around; rfl
  refine add_le_add le_rfl ?_
  calc (∑ z ∈ ring S i x, Real.sqrt (r x) * Real.sqrt (r z) * J.visit (S.loc x) (f (S.loc x)) (S.loc z)) *
        (Real.sqrt (r u) * J.pair (S.loc x) (S.loc u))
      ≤ (2 * (C * NearLeg.width ν ρ i * ((2:ℝ)^i)^3 * Threshold.boxDensity ν (2^i))) *
          (8 * response S.graph r u x) :=
        mul_le_mul (hsub.trans (mul_le_mul_of_nonneg_left hrow' zero_le_two)) hpu hpu0 (mul_nonneg zero_le_two hcw)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
