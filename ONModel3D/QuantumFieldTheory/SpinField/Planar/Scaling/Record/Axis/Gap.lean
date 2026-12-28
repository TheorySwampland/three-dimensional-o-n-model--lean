module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Block
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar.Gap

/-! Charge.gap is the normalized fourth-moment deficit in the same
cube as the susceptibility. Its contribution to the spectral loss
can be counted on each interval, with no charge for the previous
history. A positive density on every sufficiently long interval is
enough for the strict upper exponent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open Filter NonGaussian Threshold Budget
open IntegerCharge.Growth.History (State mass count sum_count)

variable {ν : State} {ζ ρ K : ℝ} {m : ℕ} {E : Set ℕ}

private theorem loss_count {D : ℕ → ℝ} {b ε : ℝ} (hε : 0 < ε)
    (h : ∀ k ≥ m, -ε ≤ D (k+1) - D k ∧ (k ∈ E → b ≤ D (k+1) - D k))
    (i j : ℕ) (hi : m ≤ i) (hj : i ≤ j) :
    b * (count E i j : ℝ) ≤ D j - D i + ε * ((j : ℝ) - i) := by
  classical
  induction j, hj using Nat.le_induction with
  | base => simp [count]
  | succ j hj ih =>
    rw [← sum_count E hj (Nat.le_succ j), Nat.cast_add, Nat.cast_succ]
    have hd := h j (hi.trans hj)
    by_cases he : j ∈ E
    · rw [show count E j (j+1) = 1 by
          simp [count,Nat.Ico_succ_singleton,Finset.filter_singleton,he],
        Nat.cast_one]
      linarith only [ih,hε,hd.2 he]
    · rw [show count E j (j+1) = 0 by simp [count,Nat.Ico_succ_singleton,he],
        Nat.cast_zero]
      linarith only [ih,hd.1]

theorem upper_of_frequent_gap (hν : IsFreeBoundaryState betaChi ν) (hζ : 0 < ζ)
    (hρ : 0 < ρ) (he : ∀ i ∈ E, ζ ≤ Charge.gap ν (2^i))
    (hc : ∀ i j : ℕ, m ≤ i → i ≤ j → ρ * ((j : ℝ) - i) - K ≤ (count E i j : ℝ)) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ 0 < C ∧ ∀ r R : ℕ, 1 ≤ r → r ≤ R →
      boxSum ν R / boxSum ν r ≤ C * ((R : ℝ) / r)^(2-ε) := by
  obtain ⟨D,hD⟩ := StatisticalMechanics.PhaseDiagram.Decay.Planar.exists_loss hν
  obtain ⟨A,hA⟩ := hD.close
  obtain ⟨b,hb,hg⟩ := hD.gain ζ hζ
  let ε := min (b*ρ/2) (1/4)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have h₁ : ε ≤ 1/4 := min_le_right ..
  have h₂ : 2*ε ≤ b*ρ := by linarith only [show ε ≤ b*ρ/2 from min_le_left ..]
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hD.drift ε hε).and (hg.and (eventually_ge_atTop m)))
  have hs (i : ℕ) (hi : N ≤ i) : -ε ≤ D (i+1) - D i ∧ (i ∈ E → b ≤ D (i+1) - D i) :=
    ⟨(hN i hi).1, fun h => (hN i hi).2.1 (he i h)⟩
  have ht (i j : ℕ) (hi : N ≤ i) (hij : i ≤ j) :
      mass ν j - mass ν i ≤ (2-ε) * ((j : ℝ) - i) + (2*A + b*K) := by
    have hd := loss_count hε hs i j hi hij
    have h₃ := mul_le_mul_of_nonneg_left (hc i j (hN i hi).2.2 hij) hb.le
    have h₄ := mul_le_mul_of_nonneg_right h₂
      (sub_nonneg.mpr (Nat.cast_le.mpr hij : (i : ℝ) ≤ j))
    unfold mass
    linarith only [hd,h₃,h₄,(abs_le.mp (hA i)).1,(abs_le.mp (hA j)).2]
  have hu : ∀ i j : ℕ, i ≤ j → mass ν j - mass ν i ≤
      (2-ε) * ((j : ℝ) - i) + (2*A + b*K + 2*N + Real.logb 2 Critical.slidingConstant) := by
    intro i j hij
    have h₃ := ht (N+i) (N+j) (Nat.le_add_right ..) (Nat.add_le_add_left hij N)
    have h₄ : mass ν (N+i) - mass ν i ≤
        2 * (((N+i : ℕ) : ℝ) - i) + Real.logb 2 Critical.slidingConstant :=
      (dyadic_bounds (state_of_free hν)).2 (Nat.le_add_left ..)
    have h₅ : mass ν j ≤ mass ν (N+j) :=
      dyadicLog_mono (boxSum_pos hν) (boxSum_mono hν) (Nat.le_add_left ..)
    push_cast at h₃ h₄
    linarith only [h₃,h₄,h₅]
  obtain ⟨C,hC,h⟩ := upper_of_dyadic hν (by linarith only [h₁] : 0 ≤ 2-ε) hu
  exact ⟨ε,C,hε,h₁,hC,h⟩

private theorem full_count {i j : ℕ} (h : ∀ k ∈ Finset.Ico i j, k ∈ E) :
    count E i j = j-i := by
  classical
  rw [count, Finset.filter_true_of_mem h, Nat.card_Ico]

/-- A uniform deficit as in the corrected record argument suffices. -/
theorem upper_of_gap (hν : IsFreeBoundaryState betaChi ν) (hζ : 0 < ζ)
    (he : ∀ᶠ j : ℕ in atTop, ζ ≤ Charge.gap ν (2^j)) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ 0 < C ∧ ∀ r R : ℕ, 1 ≤ r → r ≤ R →
      boxSum ν R / boxSum ν r ≤ C * ((R : ℝ) / r)^(2-ε) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  refine upper_of_frequent_gap hν hζ zero_lt_one (m := m) (K := 0)
    (E := Set.Ici m) hm ?_
  intro i j hi hij
  rw [full_count, Nat.cast_sub hij, one_mul, sub_zero]
  exact fun _ hk => hi.trans (Finset.mem_Ico.mp hk).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
