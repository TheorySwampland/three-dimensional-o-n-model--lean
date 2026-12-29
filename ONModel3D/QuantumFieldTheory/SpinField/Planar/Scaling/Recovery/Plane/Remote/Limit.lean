module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum

/-! Finite distant observations exhaust the full distant record in
the conditional square error of every bounded spin reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Remote

open Filter Finset MeasureTheory StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open Cell (information information_le information_eq)
open StatisticalMechanics.CenterPlane (observed observed_mono iSup_observed)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {J : Finset Site} {Q : Set Site} {F : Ω → ℝ}

private abbrev ambient : MeasurableSpace Ω := inferInstance

private theorem prediction_bound (hF : Test F 1) (M : MeasurableSpace Ω)
    (hM : M ≤ ambient) :
    ∀ᵐ σ ∂(@ProbabilityMeasure.toMeasure Ω ambient ν),
      |(@ProbabilityMeasure.toMeasure Ω ambient ν)[F | M] σ| ≤ 1 := by
  let _ : MeasurableSpace Ω := ambient
  have hlo := condExp_mono (m := M) (μ := ν.toMeasure) (integrable_const (-1:ℝ))
    (hF.integrable _) (.of_forall fun σ => (abs_le.mp (hF.2 σ)).1)
  have hhi := condExp_mono (m := M) (μ := ν.toMeasure) (hF.integrable _)
    (integrable_const (1:ℝ)) (.of_forall fun σ => (abs_le.mp (hF.2 σ)).2)
  rw [condExp_const hM] at hlo hhi
  filter_upwards [hlo,hhi] with σ h₁ h₂
  exact abs_le.mpr ⟨h₁,h₂⟩

/-- A bound uniform over finite distant subsets also holds when the
entire distant record is added to the conditioning. -/
theorem infinite_of_finite (hF : Test F 1) {ε : ℝ}
    (h : ∀ A : Finset Site, (A : Set Site) ⊆ Q →
      (∫ σ, (ν.toMeasure[F | information (↑(J ∪ A) : Set Site)] σ -
        ν.toMeasure[F | information (J : Set Site)] σ)^2 ∂ν.toMeasure) ≤ ε) :
    (∫ σ, (ν.toMeasure[F | information ((J : Set Site) ∪ Q)] σ -
        ν.toMeasure[F | information (J : Set Site)] σ)^2 ∂ν.toMeasure) ≤ ε := by
  classical
  let A (n : ℕ) := (box n).filter (fun x => x ∈ Q)
  have hA (n : ℕ) : (↑(J ∪ A n) : Set Site) = (J : Set Site) ∪ (Q ∩ (box n : Set Site)) := by
    ext x
    simp [A,and_comm]
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    ⟨fun n => information (↑(J ∪ A n) : Set Site),
      (fun n m hnm => by
        change information (↑(J ∪ A n) : Set Site) ≤ information (↑(J ∪ A m) : Set Site)
        rw [hA,hA,information_eq,information_eq]
        exact observed_mono (Set.union_subset_union_right _
          (Set.inter_subset_inter_right _ (Critical.Cut.box_subset hnm)))),
      (fun _ => information_le _)⟩
  have hSup : (⨆ n, ℱ n) = information ((J : Set Site) ∪ Q) := by
    have hℱ (n : ℕ) : ℱ n = observed 2 ((J : Set Site) ∪ (Q ∩ (box n : Set Site))) := by
      change information (↑(J ∪ A n) : Set Site) = _
      rw [hA,information_eq]
    simp only [hℱ,information_eq]
    refine le_antisymm (iSup_le fun n => observed_mono
      (Set.union_subset_union_right _ Set.inter_subset_left)) ?_
    rw [← iSup_observed]
    refine iSup_mono fun n => observed_mono ?_
    intro x hx
    exact hx.1.elim Or.inl (fun hxQ => Or.inr ⟨hxQ,hx.2⟩)
  let X := ν.toMeasure[F | information (J : Set Site)]
  let U (n : ℕ) := ν.toMeasure[F | ℱ n]
  let V := ν.toMeasure[F | information ((J : Set Site) ∪ Q)]
  have hlim : ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun n => U n σ) atTop (𝓝 (V σ)) := by
    simpa only [U,V,hSup] using (tendsto_ae_condExp (μ := ν.toMeasure) (ℱ := ℱ) F)
  have hX : Measurable X :=
    stronglyMeasurable_condExp.measurable.mono (information_le _) le_rfl
  have hU (n : ℕ) : Measurable (U n) :=
    stronglyMeasurable_condExp.measurable.mono (ℱ.le n) le_rfl
  have hnorm (n : ℕ) : ∀ᵐ σ ∂ν.toMeasure, ‖(U n σ-X σ)^2‖ ≤ (4:ℝ) := by
    filter_upwards [prediction_bound hF (ℱ n) (ℱ.le n),
      prediction_bound hF (information (J : Set Site)) (information_le _)] with σ hu hx
    change |U n σ| ≤ 1 at hu
    change |X σ| ≤ 1 at hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hu hx)) 2).trans_eq
      (by norm_num)
  have ht : Tendsto (fun n => ∫ σ, (U n σ-X σ)^2 ∂ν.toMeasure) atTop
      (𝓝 (∫ σ, (V σ-X σ)^2 ∂ν.toMeasure)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => (4:ℝ))
      (.of_forall fun n => ((hU n).sub hX).pow_const 2 |>.aestronglyMeasurable)
      (.of_forall hnorm) (integrable_const _)
      (hlim.mono fun σ hσ => (hσ.sub tendsto_const_nhds).pow 2)
  exact le_of_tendsto ht (.of_forall fun n => h (A n) (fun _ hi => (mem_filter.mp hi).2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Remote
end
