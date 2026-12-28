module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Gap
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Covariance

/-! The uniform spectral loss telescopes on any dyadic interval
in one row. Both plateau endpoint errors are bounded by constants
independent of the temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter StatisticalMechanics.PhaseDiagram Decay.Flat
open OrderedPhase.Spectral NonGaussian.Budget

private theorem log_range : ∃ K : ℝ, 0 ≤ K ∧ ∀ (β : Band) (i j : ℕ),
    Real.logb 2 (reading (input β).positive.twoPoint_nonneg plateau i) -
      Real.logb 2 (reading (input β).positive.twoPoint_nonneg plateau j) ≤ K := by
  let M := (envelopeConstant * testSize plateau)^2
  refine ⟨max 0 (Real.logb 2 M - Real.logb 2 (1/2)), le_max_left .., fun β i j => ?_⟩
  have hu : reading (input β).positive.twoPoint_nonneg plateau i ≤ M :=
    integral_component_sq_le (input β).reflected.stationary (isLatticeField _) _ _ _
  exact (sub_le_sub (Real.logb_le_logb_of_le one_lt_two (reading_pos (input β) i) hu)
    (Real.logb_le_logb_of_le one_lt_two (by norm_num) (reading_half β j))).trans (le_max_right ..)

theorem upper {D : ℝ} (hr : ∀ P, InWindow D P → RotationalVariance P first)
    (hn : ∀ P, InWindow D P → ¬ Newton P) :
    ∃ δ B : ℝ, 0 < δ ∧ Upper D (2-δ) B := by
  obtain ⟨K,hK,hlog⟩ := log_range
  obtain ⟨δ,hδ,N,hstep⟩ := uniform_loss hr hn
  refine ⟨δ, Real.logb 2 slidingConstant + δ * N + K, hδ, ?_⟩
  intro β hb i j hij hwin
  let b : Band := ⟨β,hb⟩
  let F := loss (input b).positive.twoPoint_nonneg
  let k := min j (max i N)
  have hik : i ≤ k := by unfold k; omega
  have hkj : k ≤ j := min_le_left ..
  have hsmall : (k : ℝ) - i ≤ N := sub_le_iff_le_add'.mpr
    (by exact_mod_cast (show k ≤ i + N by unfold k; omega))
  have hgain : δ * ((j : ℝ) - k) ≤ F j - F k := by
    have h (t : ℕ) (ht : k ≤ t) (ht' : t ≤ j) : δ * ((t : ℝ) - k) ≤ F t - F k := by
      induction t, ht using Nat.le_induction with
      | base => simp
      | succ t hkt ih =>
        have htj := Nat.le_of_succ_le ht'
        have hN : N ≤ t := by unfold k at hkt; omega
        have hs : δ ≤ F (t+1) - F t :=
          hstep b t hN (dyadic_mono (in_band hb) htj hwin)
        rw [Nat.cast_succ]
        linarith only [hs,ih htj]
    exact h j hkj le_rfl
  have ht : dyadicLog (X β) j - dyadicLog (X β) k ≤ (2-δ) * ((j : ℝ)-k) + K := by
    unfold F loss at hgain
    change δ * ((j : ℝ)-k) ≤ 2*j - dyadicLog (X β) j -
      Real.logb 2 (reading (input b).positive.twoPoint_nonneg plateau j) -
      (2*k - dyadicLog (X β) k -
        Real.logb 2 (reading (input b).positive.twoPoint_nonneg plateau k)) at hgain
    linarith only [hgain,hlog b k j]
  linarith only [ht,dyadic_upper (in_band hb) hik,mul_le_mul_of_nonneg_left hsmall hδ.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
