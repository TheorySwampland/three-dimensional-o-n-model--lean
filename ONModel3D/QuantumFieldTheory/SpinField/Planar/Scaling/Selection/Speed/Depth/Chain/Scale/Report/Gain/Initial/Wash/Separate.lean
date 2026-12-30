module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Correlation
import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Buffered
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The correlation of an even reading in a box with an arbitrary
reading outside, with one spatial power above two for all orders of
the outer mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Critical MeasureTheory NonGaussian StatisticalMechanics
open Equator.Window.Ramp.Budget.Trial.Relay (turn)
open Equator.Window.Ramp.Budget.Trial.Relay.Angle (evenLoss continuous_evenLoss)

local notation "Ω" => SpinConfiguration 2

private theorem hoelder_loss {ν : ProbabilityMeasure Ω} {β B : ℝ} {A D : Finset Site} {V : Ω → ℝ}
    {p : ℕ} (hp : 2 ≤ p) (hB : 0 ≤ B)
    (hb : (∫ σ, evenLoss β ν D A σ ^ p ∂ν.toMeasure) ≤ B^p)
    (hV : Measurable V) (hv₀ : ∀ σ, 0 ≤ V σ) (hv₁ : ∀ σ, V σ ≤ 1) :
    (∫ σ, evenLoss β ν D A σ * V σ ∂ν.toMeasure) ≤
      B * (∫ σ, V σ ∂ν.toMeasure)^(1-1/(p:ℝ)) := by
  have hp₁ : (1:ℝ) < p := by exact_mod_cast hp
  have hp₀ : (0:ℝ) < p := zero_lt_one.trans hp₁
  let q := (p:ℝ).conjExponent
  have hpq : (p:ℝ).HolderConjugate q := Real.HolderConjugate.conjExponent hp₁
  have hq : 1/q = 1-1/(p:ℝ) := by
    have h := hpq.inv_add_inv_eq_one
    rw [one_div,one_div]
    linarith only [h]
  have he₀ (σ : Ω) : 0 ≤ evenLoss β ν D A σ :=
    Equator.Window.Ramp.Budget.Trial.Relay.loss_nonneg _ _ _
  have hVi : Integrable V ν.toMeasure :=
    Integrable.of_bound hV.aestronglyMeasurable 1 (ae_of_all _ fun σ => by
      rw [Real.norm_of_nonneg (hv₀ σ)]
      exact hv₁ σ)
  have hVq : MemLp V (ENNReal.ofReal q) ν.toMeasure :=
    MemLp.of_bound hV.aestronglyMeasurable 1 (ae_of_all _ fun σ => by
      rw [Real.norm_of_nonneg (hv₀ σ)]
      exact hv₁ σ)
  have hVq' : Integrable (fun σ => V σ^q) ν.toMeasure :=
    Integrable.of_bound (hV.pow_const q).aestronglyMeasurable 1 (ae_of_all _ fun σ => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hv₀ σ) q)]
      exact Real.rpow_le_one (hv₀ σ) (hv₁ σ) hpq.symm.nonneg)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν.toMeasure) hpq (ae_of_all _ he₀)
    (ae_of_all _ hv₀) ((continuous_evenLoss β ν D A).memLp_of_hasCompactSupport
      (.of_compactSpace _)) hVq
  refine h.trans (mul_le_mul ?_ ?_ (Real.rpow_nonneg (integral_nonneg fun σ =>
    Real.rpow_nonneg (hv₀ σ) q) _) hB)
  · simp only [Real.rpow_natCast]
    refine (Real.rpow_le_rpow (integral_nonneg fun σ => pow_nonneg (he₀ σ) p) hb
      (by positivity)).trans_eq ?_
    rw [one_div,Real.pow_rpow_inv_natCast hB (by omega)]
  · rw [hq]
    refine Real.rpow_le_rpow (integral_nonneg fun σ => Real.rpow_nonneg (hv₀ σ) q)
      (integral_mono hVq' hVi fun σ => ?_) ?_
    · change V σ^q ≤ V σ
      exact (Real.rpow_le_rpow_of_exponent_ge' (hv₀ σ) (hv₁ σ) zero_le_one hpq.symm.lt.le).trans_eq
        (Real.rpow_one _)
    · rw [sub_nonneg]
      exact (div_le_one hp₀).mpr hp₁.le

/-- The spatial power is fixed before the order of the outer mean. -/
theorem even_correlation : ∃ γ : ℝ, 2 < γ ∧ γ < 3 ∧ ∀ p : ℕ, 2 ≤ p → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (ν : ProbabilityMeasure Ω), IsFreeBoundaryState betaChi ν →
      ∀ (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d → ∀ W V : Ω → ℝ,
        Measurable W → (∀ σ, 0 ≤ W σ) → (∀ σ, W σ ≤ 1) →
        DependsOn W (move o (box l) : Set Site) → (∀ σ, W (turn (-1) σ) = W σ) →
        Measurable V → (∀ σ, 0 ≤ V σ) → (∀ σ, V σ ≤ 1) →
        DependsOn V (move o (box d) : Set Site)ᶜ →
        (∫ σ, W σ * V σ ∂ν.toMeasure) ≤
          2 * (∫ σ, W σ ∂ν.toMeasure) * (∫ σ, V σ ∂ν.toMeasure) +
            C * ((l:ℝ)/d)^γ * (∫ σ, V σ ∂ν.toMeasure)^(1-1/(p:ℝ)) := by
  obtain ⟨γ,hγ,hγ',h⟩ := even_loss_moment
  refine ⟨γ,hγ,hγ',fun p hp => ?_⟩
  obtain ⟨C,hC,hm⟩ := h p (one_le_two.trans hp)
  refine ⟨2*C,by linarith only [hC],fun ν hν o l d hl hd W V hW h₀ h₁ hdep hE hV hv₀ hv₁ ho => ?_⟩
  have hs : move o (box l) ⊆ move o (box d) :=
    Finset.map_subset_map.mpr (LayerBridge.Surface.box_mono hd)
  refine (even_joint (free_isGibbs hν) hs hW h₀ h₁ hdep hE hV hv₀ hv₁
    ho).trans (add_le_add le_rfl ?_)
  have hB : 0 ≤ C*((l:ℝ)/d)^γ :=
    mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg (by positivity) _)
  refine (mul_le_mul_of_nonneg_left (hoelder_loss hp hB (hm ν hν o l d hl hd) hV hv₀ hv₁)
    zero_le_two).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
