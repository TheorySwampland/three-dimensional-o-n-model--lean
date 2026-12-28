module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Sector
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponential decay in physical units

The separation need not be an integer multiple of a grid spacing.
The number of potential starting sites is absorbed by halving the
exponent and increasing the lower threshold for that ratio.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior


open Height.Distance
open scoped Classical

variable {ν : Grid.Law} {W : Grid.Window} {k : ℕ} {D a P : ℝ}

private theorem absorb (P q : ℝ) (ha : 0 < a) :
    ∀ᶠ t : ℝ in atTop,
      P * t ^ q * Real.exp (-(a*t)) ≤ Real.exp (-(a/2*t)) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q (a / 2) (half_pos ha)).const_mul P
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const zero_lt_one] with t ht
  have he : -(a*t) = -(a/2) * t + -(a/2*t) := by ring
  rw [he,Real.exp_add,← mul_assoc,mul_assoc P]
  exact mul_le_of_le_one_left (Real.exp_pos _).le ht

theorem Uniform.exponential (h : Uniform ν W k D a P) (ha : 0 < a) :
    ∃ ℓ₀ R₀ : ℝ, 1 ≤ R₀ ∧
      ∀ {I : Type} [Fintype I] (N : Nets), N.k = k → N.D = D →
      ∀ (r : ℕ) (ω : Nets.Sample) (b : Bool), ℓ₀ ≤ N.length b →
      ∀ (j : I → Nets.Label) (T : Finset I) (S : Profile → I × Fin 2 → Observable)
        (c : Site) (R : ℝ), R₀ * N.length b ≤ R →
      Layout N W ν r ω b j T S c R →
      ∀ A B : Finset Site, (∀ x ∈ A, ‖x-c‖ ≤ 3 * R) → (∀ x ∈ B, 40 * R < ‖x-c‖) →
      (∫ η, Height.Endpoint.tv ν (S (Height.level N.k N.D η)) A B ∂Height.law.toMeasure)
        ≤ Real.exp (-(a/2 * (R / N.length b))) := by
  obtain ⟨ℓ₀,M₀,h⟩ := h
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1:ℝ)).and ((eventually_ge_atTop M₀).and (absorb P 3 ha)))
  obtain ⟨hp,_⟩ := hR₀ R₀ le_rfl
  refine ⟨ℓ₀,R₀,hp,?_⟩
  intro I _ N hk hD r ω b hℓ j T S c R hR hl A B hA hB
  have hu := N.length_pos b
  have hn := (le_div_iff₀ hu).mpr hR
  have hz := (mul_pos (zero_lt_one.trans_le hp) hu).trans_le hR
  obtain ⟨_,hm,hc⟩ := hR₀ _ hn
  refine (h _ hm N hk hD r ω b hℓ j T S c R ?_ ?_ hl A B hA hB).trans hc
  · rw [div_mul_cancel₀ _ hu.ne']
    linarith
  · rw [mul_assoc,div_mul_cancel₀ _ hu.ne']
    linarith

theorem Uniform.exponential_sector (h : Uniform ν W k D a P) (ha : 0 < a) :
    Nets.SectorBound ν W k D (a / 2) 1 0 := by
  obtain ⟨ℓ₀,M₀,h⟩ := h.sector
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.1 ((eventually_ge_atTop M₀).and (absorb P 3 ha))
  refine ⟨ℓ₀,R₀,?_⟩
  intro M hM N hk hD hc hl hn r hr ω t ht i hi S hs hfull δ hδ A B hA hB
  have hh := hR₀ M hM
  rw [Real.rpow_zero,mul_one,one_mul]
  exact (h M hh.1 N hk hD hc hl hn r hr ω t ht i hi S hs hfull δ hδ A B hA hB).trans hh.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
