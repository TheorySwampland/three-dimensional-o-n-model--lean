module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Seam.Calculus
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Remote.Limit

/-! Exhaust both the retained region and the deleted region by finite
pieces. The same uniform conditional square bound holds on the full
regions, including an unbounded retained exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Seam

open Filter Finset MeasureTheory StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open Cell (information information_le information_eq)
open StatisticalMechanics.CenterPlane (observed observed_mono iSup_observed)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S T : Set Site}
    {F : SpinConfiguration 2 → ℝ} {ε : ℝ}

private def exhaust (S : Set Site) (n : ℕ) : Finset Site := by
  classical
  exact (box n).filter fun x => x ∈ S

private theorem exhaust_set (S : Set Site) (n : ℕ) :
    (exhaust S n : Set Site) = S ∩ (box n : Set Site) := by
  ext x
  simp [exhaust,and_comm]

private theorem exhaust_union (S T : Set Site) (n : ℕ) :
    exhaust (S ∪ T) n = exhaust S n ∪ exhaust T n := by
  ext x
  simp only [exhaust,Finset.mem_filter,Finset.mem_union,Set.mem_union]
  tauto

private def records (S : Set Site) : Filtration ℕ (inferInstance : MeasurableSpace (SpinConfiguration 2)) :=
  ⟨fun n => information (exhaust S n : Set Site),
    fun n m hnm => by
      change information (exhaust S n : Set Site) ≤ information (exhaust S m : Set Site)
      rw [exhaust_set,exhaust_set,information_eq,information_eq]
      exact observed_mono (Set.inter_subset_inter_right _ (Critical.Cut.box_subset hnm)),
    fun _ => information_le _⟩

private theorem records_sup (S : Set Site) :
    (⨆ n, records S n) = information S := by
  have he (n : ℕ) : records S n = observed 2 (S ∩ (box n : Set Site)) := by
    change information (exhaust S n : Set Site) = _
    rw [exhaust_set,information_eq]
  simp only [he,information_eq]
  refine le_antisymm (iSup_le fun n => observed_mono Set.inter_subset_left) ?_
  rw [← iSup_observed]

theorem full_of_finite (hF : Test F 1)
    (h : ∀ (J Q : Finset Site), (J : Set Site) ⊆ S → (Q : Set Site) ⊆ T →
      gap ν J (Q : Set Site) F ≤ ε) :
    (∫ σ, (ν.toMeasure[F | information (S ∪ T)] σ -
      ν.toMeasure[F | information S] σ)^2 ∂ν.toMeasure) ≤ ε := by
  let X (A : Set Site) (n : ℕ) := ν.toMeasure[F | records A n]
  have hl (A : Set Site) : ∀ᵐ σ ∂ν.toMeasure,
      Tendsto (fun n => X A n σ) atTop (𝓝 (ν.toMeasure[F | information A] σ)) := by
    simpa only [X,records_sup] using
      (tendsto_ae_condExp (μ := ν.toMeasure) (ℱ := records A) F)
  have hm (A : Set Site) (n : ℕ) : Measurable (X A n) :=
    stronglyMeasurable_condExp.measurable.mono ((records A).le n) le_rfl
  have hn (n : ℕ) : ∀ᵐ σ ∂ν.toMeasure, ‖(X (S ∪ T) n σ-X S n σ)^2‖ ≤ (4:ℝ) := by
    filter_upwards [Remote.prediction_bound (ν := ν) hF (records (S ∪ T) n) ((records (S ∪ T)).le n),
      Remote.prediction_bound (ν := ν) hF (records S n) ((records S).le n)] with σ h₁ h₂
    change |X (S ∪ T) n σ| ≤ 1 at h₁
    change |X S n σ| ≤ 1 at h₂
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add h₁ h₂)) 2).trans_eq
      (by norm_num)
  have ht :
      Tendsto (fun n => ∫ σ, (X (S ∪ T) n σ-X S n σ)^2 ∂ν.toMeasure) atTop
        (𝓝 (∫ σ, (ν.toMeasure[F | information (S ∪ T)] σ -
          ν.toMeasure[F | information S] σ)^2 ∂ν.toMeasure)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => (4:ℝ))
      (.of_forall fun n => ((hm (S ∪ T) n).sub (hm S n)).pow_const 2 |>.aestronglyMeasurable)
      (.of_forall hn) (integrable_const _)
      ((hl (S ∪ T)).mp ((hl S).mono fun _ h₀ h₁ => (h₁.sub h₀).pow 2))
  refine le_of_tendsto ht (.of_forall fun n => ?_)
  have hb := h (exhaust S n) (exhaust T n) (by rw [exhaust_set]; exact Set.inter_subset_left)
    (by rw [exhaust_set]; exact Set.inter_subset_left)
  change (∫ σ, (ν.toMeasure[F | information (exhaust (S ∪ T) n : Set Site)] σ -
      ν.toMeasure[F | information (exhaust S n : Set Site)] σ)^2 ∂ν.toMeasure) ≤ ε
  rw [exhaust_union,Finset.coe_union]
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Seam
end
