module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Flow.Growth
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dimension-free continuation from a single positive-precision estimate
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Flow

open MeasureTheory Gap.Report

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} {a b t u : ℝ}

open Filter
open scoped Topology

variable {K : ℕ} {C H ε : ℝ}

/-- The required initial precision depends only on the error budget
and the common tail constants, including when the dimension varies. -/
def Propagation (C H t u ε δ : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : Evolution μ) {L : (Ω → ℝ) → ℝ}, Triangle L → Growth μ L C H →
      Bound P L u δ → Bound P L t ε

theorem advance (hC : 0 < C) (hH : 0 < H) (hk : (8*H)^2 ≤ (K:ℝ))
    (ht : 0 ≤ t) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ Propagation C H t (ratio K * t) ε δ := by
  have hp : Tendsto (fun n : ℕ => 2*C*(1/2:ℝ)^n) atTop (𝓝 0) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
    simpa only [mul_zero] using hh.const_mul (2*C)
  obtain ⟨N,hN,hn⟩ := ((eventually_gt_atTop 0).and (hp.eventually (gt_mem_nhds he))).exists
  refine ⟨2*C*(1/16)^N,by positivity,?_⟩
  intro Ω _ μ _ P L hL h hs
  exact (step ht hL h hC hH hk hN hs).weaken hn.le

theorem many (hC : 0 < C) (hH : 0 < H) (hk : (8*H)^2 ≤ (K:ℝ))
    (ht : 0 < t) (he : 0 < ε) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ Propagation C H t (ratio K ^ n * t) ε δ := by
  have hk' : 0 < K := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hk)
  induction n generalizing t ε with
  | zero =>
    refine ⟨ε,he,?_⟩
    rw [pow_zero,one_mul]
    intro Ω _ μ _ P L _ _ hs
    exact hs
  | succ n ih =>
    obtain ⟨d,hd,hstep⟩ := advance hC hH hk ht.le he
    obtain ⟨δ,hδ,hnext⟩ := ih (mul_pos (zero_lt_one.trans (ratio_gt hk')) ht) hd
    rw [pow_succ,mul_assoc]
    refine ⟨δ,hδ,?_⟩
    intro Ω _ μ _ P L hL h hs
    exact hstep P hL h (hnext P hL h hs)

/-- A scalar test estimate at one large time u gives one at every
positive time t. No complex extension of the flow is used. -/
theorem propagation (hC : 0 < C) (hH : 0 < H)
    (ht : 0 < t) (hu : 0 ≤ u) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ Propagation C H t u ε δ := by
  obtain ⟨K,hK⟩ := exists_nat_gt ((8*H)^2)
  have hk : 0 < K := Nat.cast_pos.mp (lt_of_le_of_lt (sq_nonneg _) hK)
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (ratio_gt hk)).atTop_mul_const ht
    |>.eventually (eventually_ge_atTop u)).exists
  obtain ⟨δ,hδ,h⟩ := many hC hH hK.le ht he n
  refine ⟨δ,hδ,?_⟩
  intro Ω _ μ _ P L hL hg hs
  exact h P hL hg (hs.later hu hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Flow
end
