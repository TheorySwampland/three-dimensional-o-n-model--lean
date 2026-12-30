module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Slim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A vector near vectors of local functions of growing size is slim. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Recovery.Letter (Sensor)
open Meet.Reading (Hilbert)
open Spin (joint)
open Real (exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

theorem approach {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ k : ℕ, 0 < k → ∀ c₁ : ℝ, 0 < c₁ → ∀ K : ℕ, ∃ d > (0:ℝ), ∃ C > (0:ℝ),
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
        {L : ℕ} {p : Letters A} {P : Sensor A 0 L} {κ δ' : ℝ} (h : Reported ν p P κ δ') {V : Hilbert p}
        {H : ℕ → (Site → A) → Ω → ℝ} {C₁ M : ℝ}, δ' ≤ δ → 0 ≤ C₁ → 1 ≤ M →
        (∀ R, 1 ≤ R → Centered L (R+K) (H R)) →
        (∀ R, 1 ≤ R → (∫ q, |lift (H R) q|^(4*k) ∂joint (reader P) ν) ≤ M) →
        (∀ R : ℕ, 1 ≤ R → MemLp (V - h.vector (H R) : Hilbert p) (2*k : ℕ) p.toMeasure ∧
          lpNorm (V - h.vector (H R) : Hilbert p) (2*k : ℕ) p.toMeasure ≤ C₁*exp (-(c₁*R))) →
        Slim h.entries_pos (2*k) d (C*(C₁+M)) V := by
  obtain ⟨δ,hδ,htail⟩ := vector_tail hν
  refine ⟨δ,hδ,fun k hk c₁ hc₁ K => ?_⟩
  obtain ⟨C₂,hC₂,c₂,hc₂,h₂⟩ := htail k hk
  let d := min (c₁/4) c₂
  have hd : 0 < d := lt_min (by positivity) hc₂
  let r₀ := 4*K+100
  refine ⟨d,hd,2*exp c₁+C₂+2*exp (d*r₀),by positivity,?_⟩
  intro A _ _ _ _ L p P κ δ' h V H C₁ M hδ' hC₁ hM hH hmom hnear
  have hk₂ : 1 ≤ 2*k := by omega
  have hM₀ : 0 < M := one_pos.trans_le hM
  have hV : MemLp V (2*k : ℕ) p.toMeasure ∧ lpNorm V (2*k : ℕ) p.toMeasure ≤ C₁+M := by
    obtain ⟨a₁,a₂⟩ := h.vector_moment (hH 1 le_rfl).toLocal (show 0 < 4*k by omega)
    have a₃ : lpNorm (h.vector (H 1)) (4*k : ℕ) p.toMeasure ≤ M := by
      refine (pow_le_pow_iff_left₀ lpNorm_nonneg hM₀.le (show 4*k ≠ 0 by omega)).mp ?_
      exact (a₂.trans (hmom 1 le_rfl)).trans (le_self_pow₀ hM (by omega))
    have a₄ := lp_add hk₂ (hnear 1 le_rfl) (lp_exponent (show 2*k ≤ 4*k by omega) ⟨a₁,a₃⟩)
    rw [sub_add_cancel] at a₄
    refine ⟨a₄.1,a₄.2.trans (add_le_add (mul_le_of_le_one_right hC₁ (Real.exp_le_one_iff.mpr ?_)) le_rfl)⟩
    push_cast
    linarith only [hc₁]
  have hQ : 0 ≤ C₁+M := by positivity
  refine ⟨⟨hV.1,hV.2.trans (le_mul_of_one_le_left hQ ?_)⟩,fun r => ?_⟩
  · have := Real.one_le_exp (show 0 ≤ d*r₀ by positivity)
    have := Real.exp_pos c₁
    linarith
  by_cases hr : r₀ ≤ r
  · let R := r/4
    have hR : 1 ≤ R := by omega
    have a₁ := hnear R hR
    have a₂ := h₂ h hδ' (hH R hR) hM (hmom R hR) (show 2*(R+K)+32 ≤ r by omega) (Nat.le_succ r)
    have hW := (h.vector_moment (hH R hR).toLocal (show 0 < 2*k by omega)).1
    refine (lp_step h.entries_pos hk₂ a₁ hW a₂).trans ?_
    have h₃ : exp (-(c₁*R)) ≤ exp c₁*exp (-(d*r)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h₄ : (r:ℝ) ≤ 4*R+4 := by exact_mod_cast (show r ≤ 4*R+4 by omega)
      have h₅ : d ≤ c₁/4 := min_le_left _ _
      have h₆ := mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg (α := ℝ) r)
      nlinarith only [h₄,h₆,hc₁]
    have h₄ : exp (-(c₂*r)) ≤ exp (-(d*r)) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right (min_le_right (c₁/4) c₂) (Nat.cast_nonneg (α := ℝ) r)
      linarith only [this]
    have he := Real.exp_pos (-(d*r))
    calc
      _ ≤ C₁*(exp c₁*exp (-(d*r))) + C₁*(exp c₁*exp (-(d*r))) + C₂*M*exp (-(d*r)) := by gcongr
      _ = (2*exp c₁*C₁ + C₂*M)*exp (-(d*r)) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ he.le
        have e₁ : 0 ≤ 2*exp c₁*M := by positivity
        have e₂ : 0 ≤ C₂*C₁ := by positivity
        have e₃ : 0 ≤ 2*exp (d*r₀)*(C₁+M) := by positivity
        linarith only [e₁,e₂,e₃]
  · refine (step_lp hk₂ hV r (r+1)).2.trans ?_
    have h₃ : 1 ≤ exp (d*r₀)*exp (-(d*r)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h₄ : (r:ℝ) ≤ r₀ := by exact_mod_cast (not_le.mp hr).le
      nlinarith only [h₄,hd]
    have h₅ : 0 ≤ (2*exp c₁+C₂)*(C₁+M)*exp (-(d*r)) := by positivity
    have h₆ := mul_le_mul_of_nonneg_left h₃ hQ
    linarith only [h₅,h₆]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
