module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Remote.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Remote.Limit
import Mathlib.Tactic.NormNum

/-! Conditional Pinsker bounds the mean square gain in predicting a
local reading from a larger finite record at the same temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Remote

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Length (Band)
open StatisticalMechanics Finset
open Equator.Window.Ramp
open Budget.Trial Budget.Trial.Magnetic
open Planar.Stress.Fixed.Gap.Report (Test)
open Recovery.Cell (information information_le)
open Recovery.Plane.Remote (markAt markAt_test original_law)
open UniqueCFT.Entropy
open Detect.Window.Ramp.Shell.Fisher (priceOf priceOf_eq priceOf_nonneg cmi_price)
open scoped ENNReal
open scoped Topology


variable (β : Band) {J P Q : Finset Site} {F : SpinConfiguration 2 → ℝ}

local notation "ν₀" => XY.freeState β

private theorem marginal (A : Finset Site) :
    White.H ν₀ 1 (truth A) = Detect.Displacement.Report.Layer.marginalEntropy β ν₀ A := by
  have h := Detect.Window.Ramp.Shell.spin_entropy
    (LayerBridge.Surface.inRegion_of_gibbs (XY.freeState_gibbs β) A) 1 (Subset.refl A)
  refine Eq.trans ?_ h
  exact (Shell.H_of_subset ν₀ 1 (by rw [sites_truth])).symm

theorem finite_gap (hPQ : Disjoint P Q)
    (hF : Test F 1) (hdep : DependsOn F (P : Set Site)) :
    (∫ σ, ((ν₀).toMeasure[F | information (↑(J ∪ Q) : Set Site)] σ -
        (ν₀).toMeasure[F | information (J : Set Site)] σ)^2 ∂(ν₀).toMeasure) ≤
      2 * Guard.information β J P Q := by
  have hν := XY.freeState_free (Length.in_band β.property).1.le
  let U := (J ∪ Q) ∪ P
  let B := P \ J
  have hJQ : J ∪ Q ⊆ U := subset_union_left
  have hJ : J ⊆ U := subset_union_left.trans hJQ
  have hQ : Q ⊆ U := subset_union_right.trans hJQ
  have hB : B ⊆ U \ (J ∪ Q) := by
    intro i hi
    obtain ⟨hp,hj⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_union_right _ hp,
      fun h => (mem_union.mp h).elim hj (fun hq => disjoint_left.mp hPQ hp hq)⟩
  have hB₀ : B ⊆ U \ J := hB.trans (sdiff_subset_sdiff (Subset.refl _) subset_union_left)
  have hP₀ : P ⊆ J ∪ B := by
    intro i hi
    by_cases hj : i ∈ J
    · exact mem_union_left _ hj
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,hj⟩)
  have hP₁ : P ⊆ (J ∪ Q) ∪ B := hP₀.trans (union_subset_union_left subset_union_left)
  let ρ := Magnetic.law ν₀ 1 ∅
  let S := forecast β ν₀ U J B F
  let T := forecast β ν₀ U (J ∪ Q) B F
  let C := priceOf β ν₀ 1 U J Q B ∅ ∅
  have hS : Test S 1 := forecast_test hB₀ hF
  have hT : Test T 1 := forecast_test hB hF
  have hpoint (p : Sample) : (T p-S p)^2 ≤ 2*C p := by
    have hprice := priceOf_eq (β := β.val) ν₀ 1 ∅ ∅ p hB
    have hk := Planar.Stress.Fixed.Construction.Posterior.pinsker
      (hprice ▸ ENNReal.ofReal_ne_top :
        InformationTheory.klDiv (Detect.Window.Ramp.Budget.Trial.Magnetic.reading β ν₀ 1 U (J ∪ Q) ∅ ∅ p B)
          (Detect.Window.Ramp.Budget.Trial.Magnetic.reading β ν₀ 1 U J ∅ ∅ p B) ≠ ⊤)
    rw [hprice,ENNReal.toReal_ofReal (priceOf_nonneg (β := β.val) ν₀ 1 ∅ ∅ p hB)] at hk
    have ht := (markAt_test hF B p).variation
      (μ := Detect.Window.Ramp.Budget.Trial.Magnetic.reading β ν₀ 1 U (J ∪ Q) ∅ ∅ p B)
      (ν := Detect.Window.Ramp.Budget.Trial.Magnetic.reading β ν₀ 1 U J ∅ ∅ p B)
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (ht.trans_eq (one_mul _)) 2).trans hk
  obtain ⟨hi,hc⟩ := cmi_price (ν := ν₀) (D := ∅) (A := ∅) 1
    (resamplesWindow_of_gibbs (free_isGibbs hν) U) hJ hQ hB (by simp) (by simp)
  have hcost : (∫ p, C p ∂ρ) = Guard.information β J P Q := by
    have he : B ∪ J = P ∪ J := sdiff_union_self_eq_union
    change (∫ p, C p ∂ρ) = _
    rw [hc]
    simp only [Magnetic.labels,Magnetic.fresh,White.labels,image_empty,union_empty,
      Magnetic.cmi_old]
    rw [cmi_symm,Guard.cmi_eq]
    unfold UniqueCFT.Entropy.cmi
    simp only [← truth_union,marginal β,he]
  have htest : Test (fun p => (T p-S p)^2) 4 := by
    refine ⟨(hT.1.sub hS.1).pow_const 2,fun p => ?_⟩
    change |(T p-S p)^2| ≤ 4
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (add_le_add (hT.2 p) (hS.2 p))) 2).trans_eq (by norm_num)
  have hsq := integral_mono (htest.integrable ρ) (hi.const_mul 2) hpoint
  rw [integral_const_mul,hcost] at hsq
  let X₁ := (ν₀).toMeasure[F | information (↑(J ∪ Q) : Set Site)]
  let X₀ := (ν₀).toMeasure[F | information (J : Set Site)]
  have h₁ : T =ᵐ[ρ] fun p => X₁ p.1.1 := forecast_ae hν hJQ hB hP₁ hF hdep
  have h₀ : S =ᵐ[ρ] fun p => X₀ p.1.1 := forecast_ae hν hJ hB₀ hP₀ hF hdep
  have hx₁ : Measurable X₁ := stronglyMeasurable_condExp.measurable.mono (information_le _) le_rfl
  have hx₀ : Measurable X₀ := stronglyMeasurable_condExp.measurable.mono (information_le _) le_rfl
  have he : (∫ p, (T p-S p)^2 ∂ρ) =
      ∫ σ, (X₁ σ-X₀ σ)^2 ∂(ν₀).toMeasure := by
    calc
      _ = ∫ p, (X₁ p.1.1-X₀ p.1.1)^2 ∂ρ :=
        integral_congr_ae (by filter_upwards [h₁,h₀] with p h₁p h₀p; rw [h₁p,h₀p])
      _ = ∫ σ, (X₁ σ-X₀ σ)^2 ∂ρ.map (fun p : Sample => p.1.1) :=
        (integral_map (μ := ρ) (original_law ν₀).measurable.aemeasurable
          ((hx₁.sub hx₀).pow_const 2).aestronglyMeasurable).symm
      _ = _ := by rw [(original_law ν₀).map_eq]
  exact he.symm.trans_le hsq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Remote
end
