module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private.Cost
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.FieldSimp

/-! The pointwise private remainder is dominated by the sum of the
absolute signed masses. Only this dominating function needs integrability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private

open MeasureTheory Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open UniqueCFT.Report (Law)

theorem integrated {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {A J : Type} [Fintype A] [Fintype J] {m : ℕ} {L W Δ d : ℝ} {f : (J → ℝ) → ℝ}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (P : Ω → ↥(box m) → Law A) (V : Ω → ↥(box m) → A → ℝ)
    (w : J → ↥(box m) → ℝ) (H : J → A → ℝ)
    (hW : 0 ≤ W) (h : Noise.Control f L) (hV : ∀ σ i, ∑ a, V σ i a = 0)
    (hw : ∀ j i, |w j i| ≤ (width m:ℝ)^Δ * (W/(width m:ℝ)^3))
    (hH : ∀ j a, |H j a| ≤ 1) (hv : ∀ i a, Continuous fun σ => V σ i a)
    (hmean : ∀ i, (∫ σ, ∑ a, |V σ i a| ∂μ) ≤ d) :
    let X := Noise.column w H
    ∫ σ, |differential (P σ) (V σ) (fun y => f (Noise.input X y)) -
      fderiv ℝ f (Noise.expected (P σ) X) (direction (V σ) X)| ∂μ ≤
        fee (Fintype.card J) L W Δ m * d := by
  let X := Noise.column w H
  let b : ℝ := width m
  let B := b^Δ*(W/b^3)
  let C := fee (Fintype.card J) L W Δ m
  have hb : 0 < b := Nat.cast_pos.mpr (width_pos _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := fee_nonneg _ h.nonneg hW Δ m
  have hc : (Fintype.card ↥(box m):ℝ) = b^3 := by
    rw [Fintype.card_coe,box_card,Nat.cast_pow]
    rfl
  have hcont (i : ↥(box m)) : Continuous (fun σ => ∑ a, |V σ i a|) :=
    continuous_finsetSum _ fun a _ => (hv i a).abs
  have hi (i : ↥(box m)) : Integrable (fun σ => ∑ a, |V σ i a|) μ :=
    (hcont i).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsum : Integrable (fun σ => ∑ i, ∑ a, |V σ i a|) μ :=
    (continuous_finsetSum _ fun i _ => hcont i).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpoint (σ : Ω) : |differential (P σ) (V σ) (fun y => f (Noise.input X y)) -
      fderiv ℝ f (Noise.expected (P σ) X) (direction (V σ) X)| ≤
        (C/b^3)*(∑ i, ∑ a, |V σ i a|) := by
    refine (linearize (P σ) (V σ) X (hV σ) h hB (Noise.column_le w H hB hw hH)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _)
    exact (le_div_iff₀ (pow_pos hb 3)).mpr (fee_bound (P σ) w H h.nonneg hW hw hH)
  change (∫ σ, |differential (P σ) (V σ) (fun y => f (Noise.input X y)) -
      fderiv ℝ f (Noise.expected (P σ) X) (direction (V σ) X)| ∂μ) ≤ C*d
  calc
    _ ≤ ∫ σ, (C/b^3)*(∑ i, ∑ a, |V σ i a|) ∂μ :=
      integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hsum.const_mul _) (.of_forall hpoint)
    _ = (C/b^3)*(∑ i, ∫ σ, ∑ a, |V σ i a| ∂μ) := by
      rw [integral_const_mul,integral_finsetSum _ fun i _ => hi i]
    _ ≤ (C/b^3) * ∑ _i : ↥(box m), d :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hmean i) (by positivity)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc]
      field_simp

theorem differential_continuous {Ω : Type*} [TopologicalSpace Ω]
    {I A : Type} [Fintype I] [Fintype A] [DecidableEq I]
    (P : Ω → I → Law A) (V : Ω → I → A → ℝ) (f : (I → A) → ℝ)
    (hp : ∀ i a, Continuous fun σ => (P σ i).mass a)
    (hv : ∀ i a, Continuous fun σ => V σ i a) :
    Continuous (fun σ => differential (P σ) (V σ) f) := by
  simp only [differential,Law.mean,Law.array]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ =>
    (hv i a).mul (continuous_finsetSum _ fun y _ =>
      (continuous_finsetProd _ fun j _ => hp j (y j)).mul continuous_const)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private
end
