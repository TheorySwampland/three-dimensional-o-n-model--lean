module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Approximation

/-! Pass the comparison to every Borel record of the protected sites
and then to nonnegative tests of arbitrary size. The same constant
works for all admissible radii and all temperatures of the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

open MeasureTheory
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.WallGate (bounded_comparison)
open NonGaussian (betaChi)
open Thermal.Ring (Fits radius inner)
open Ring.Lattice (state)
open Current (standardCurvature BoundedTwist)
open scoped ENNReal

variable {B K R n : ℕ} {C b : ℝ}

/-- The joint marginal of an arbitrary measurable record. No
independence between the two protected ends is assumed. -/
theorem marginal (hK : 1 ≤ K) (hR : 10 ≤ R) (hC : 0 ≤ C)
    (hi : standardCurvature (R / 5) ≤ C) (ho : standardCurvature (K * R / 5) ≤ C)
    (hb : 0 ≤ b) (hb' : b ≤ betaChi) {Y : Type*} [MeasurableSpace Y]
    (f : SpinConfiguration 2 → Y) (hf : Measurable f) (hd : DependsOn f (ends K R)) :
    (state K R betaChi).toMeasure.map f ≤
      ENNReal.ofReal (cost C) • (state K R b).toMeasure.map f := by
  refine Measure.le_iff.mpr fun A hA => ?_
  let F : SpinConfiguration 2 → ℝ := (f ⁻¹' A).indicator 1
  have hF : IsBoundedObservable F := by
    refine ⟨measurable_one.indicator (hf hA), 1, fun σ => ?_⟩
    simp only [F, Set.indicator]
    split <;> simp
  have hdep : DependsOn F (ends K R) := by
    intro σ τ he
    exact congrArg (A.indicator (1 : Y → ℝ)) (hd he)
  have hu := bounded_comparison (state K R betaChi) (fun _ : Unit => state K R b)
    (fun _ => ends K R) (C := cost C) (fun X hX hpos hloc => by
      simpa only [Fintype.prod_unique] using
        continuous_estimate hK hR hC hi ho hb hb' (hX ()) (hpos ()) (hloc ()))
    (fun _ => F) (fun _ => hF) (fun _ => hdep)
  have hp (σ) : |F σ| = F σ :=
    abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) σ)
  simp only [Fintype.prod_unique, hp] at hu
  simp only [F, integral_indicator_one (hf hA)] at hu
  rw [Measure.map_apply hf hA, smul_apply, smul_eq_mul, Measure.map_apply hf hA]
  have ht := ENNReal.ofReal_le_ofReal hu
  rwa [ENNReal.ofReal_mul (cost_pos C).le, ofReal_measureReal, ofReal_measureReal] at ht

/-- Nonnegative readings of both ends. This includes unbounded
functions of all the exterior spins. -/
def Dominates (K R : ℕ) (b D : ℝ) : Prop :=
  ∀ f : SpinConfiguration 2 → ℝ≥0∞, Measurable f → DependsOn f (ends K R) →
    (∫⁻ σ, f σ ∂(state K R betaChi).toMeasure) ≤
      ENNReal.ofReal D * ∫⁻ σ, f σ ∂(state K R b).toMeasure

theorem dominates (hK : 1 ≤ K) (hR : 10 ≤ R) (hC : 0 ≤ C)
    (hi : standardCurvature (R / 5) ≤ C) (ho : standardCurvature (K * R / 5) ≤ C)
    (hb : 0 ≤ b) (hb' : b ≤ betaChi) : Dominates K R b (cost C) := by
  intro f hf hd
  have ht := lintegral_mono' (marginal hK hR hC hi ho hb hb' f hf hd) (le_refl id)
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map measurable_id hf,
    lintegral_map measurable_id hf] at ht
  exact ht

theorem radius_lower (hB : 8 < B) (hn : Fits B K n) : 10 ≤ radius B K n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hn.outer_steps)
  have hb : (8 : ℝ) < B := by exact_mod_cast hB
  have h₁ : (2 : ℝ) ≤ inner B K * n := by
    exact_mod_cast (Nat.le_floor_iff (show 0 ≤ inner B K * n by
      unfold Ring.inner
      positivity)).mp hn.inner_steps
  have h₂ := (lt_div_iff₀ hn').mp hn.near
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0 : ℝ) ≤ 4 * B by positivity)
  have hr : (10 : ℝ) ≤ radius B K n := by linarith only [hb, h₂, h₃]
  exact_mod_cast hr

/-- Choose the constant before the collar, window ratio, lattice length
or dose. The estimate includes complete deletion of internal edges. -/
theorem uniform (ht : BoundedTwist) :
    ∃ D > (0 : ℝ), ∀ B K n : ℕ, 8 < B → 256 ≤ K → Fits B K n →
      ∀ b ∈ Set.Icc 0 betaChi, Dominates K (radius B K n) b D := by
  obtain ⟨C, hC, h⟩ := ht
  refine ⟨cost C, cost_pos C, fun B K n hB hK hn b hb => ?_⟩
  have hR := radius_lower hB hn
  have hk : 1 ≤ K := by omega
  have hKR := hR.trans (Nat.le_mul_of_pos_left _ hk)
  exact dominates hk hR hC.le (h _ (by omega)) (h _ (by omega)) hb.1 hb.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete
end
