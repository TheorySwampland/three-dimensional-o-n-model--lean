module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Blue
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelPair

/-! The free current conditioned on a feasible interface charge. The
partition function cancels when normalising the sector, leaving the
ratio of two spin expectations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

namespace XY
namespace Current

variable {Λ : Finset Site} {β : ℝ} {d : ↥Λ → ℤ}

/-- Feasibility refers to the positive weight of a completion. -/
def BlueFeasible (β : ℝ) (d : ↥Λ → ℤ) : Prop :=
  ∃ m, 0 < divergenceMass .blue β Λ d m

theorem blue_feasible_of_inside (hβ : 0 < β) (m : Multiplicity Λ) (hi : Label.BlueInside m)
    (hd : ∀ x : ↥Λ, divergence (extendCounts Λ m) x.val = d x) : BlueFeasible β d := by
  classical
  refine ⟨m,?_⟩
  rw [divergenceMass,ite_eq_left hd,Label.blue_weight,ite_eq_left hi]
  apply div_pos _ (partition_pos _ _ _)
  refine Finset.prod_pos fun a _ => div_pos (pow_pos ?_ _) (by positivity)
  exact half_pos hβ

theorem blueMass_pos (hβ : 0 ≤ β) (h : BlueFeasible β d) : 0 < blueMass β d := by
  obtain ⟨m,hm⟩ := h
  have hs := hasSum_divergenceMass_fourier .blue β Λ d
  rw [blueMass,← hs.tsum_eq]
  exact hs.summable.tsum_pos (divergenceMass_nonneg .blue hβ d) m hm

theorem hasSum_blue_normalized (hβ : 0 ≤ β) (h : BlueFeasible β d) :
    HasSum (fun m => divergenceMass .blue β Λ d m / blueMass β d) 1 := by
  have hs : HasSum (divergenceMass .blue β Λ d) (blueMass β d) :=
    hasSum_divergenceMass_fourier .blue β Λ d
  simpa only [div_self (blueMass_pos hβ h).ne'] using hs.div_const (blueMass β d)

theorem blue_normalized_nonneg (hβ : 0 ≤ β) (h : BlueFeasible β d) (m : Multiplicity Λ) :
    0 ≤ divergenceMass .blue β Λ d m / blueMass β d :=
  div_nonneg (divergenceMass_nonneg .blue hβ d m) (blueMass_pos hβ h).le

def bluePMF (hβ : 0 ≤ β) (h : BlueFeasible β d) : PMF (Multiplicity Λ) :=
  ⟨fun m => ENNReal.ofReal (divergenceMass .blue β Λ d m / blueMass β d),by
    have hs := hasSum_blue_normalized hβ h
    have he : ∑' m, ENNReal.ofReal (divergenceMass .blue β Λ d m / blueMass β d) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (blue_normalized_nonneg hβ h) hs.summable,
        hs.tsum_eq,ENNReal.ofReal_one]
    exact he ▸ CompleteLattice.summable.hasSum⟩

def blueLaw (hβ : 0 ≤ β) (h : BlueFeasible β d) : ProbabilityMeasure (Multiplicity Λ) :=
  ⟨(bluePMF hβ h).toMeasure,inferInstance⟩

theorem blueLaw_singleton (hβ : 0 ≤ β) (h : BlueFeasible β d) (m : Multiplicity Λ) :
    (blueLaw hβ h).toMeasure {m} =
      ENNReal.ofReal (divergenceMass .blue β Λ d m / blueMass β d) :=
  (bluePMF hβ h).toMeasure_apply_singleton m (measurableSet_singleton m)

theorem blueLaw_count (hβ : 0 ≤ β) (h : BlueFeasible β d) (e : ↥(incidentBonds Λ))
    (hx : e.val.1 ∈ Λ) (hy : target e.val ∈ Λ) :
    Integrable (fun m => (count m e : ℝ)) (blueLaw hβ h).toMeasure ∧
      (∫ m, (count m e : ℝ) ∂(blueLaw hβ h).toMeasure) =
        β * (blueNumerator β d e / blueMass β d) := by
  refine integral_of_weighted_sum (blueLaw_singleton hβ h) (blue_normalized_nonneg hβ h)
    (fun _ => Nat.cast_nonneg _) ?_
  simpa only [mul_div_assoc] using (hasSum_blue_count β d e hx hy).div_const (blueMass β d)

theorem blueLaw_count_lower (hβ : 0 ≤ β) (h : BlueFeasible β d) (e : ↥(incidentBonds Λ))
    (hx : e.val.1 ∈ Λ) (hy : target e.val ∈ Λ) :
    β * readings (freeLaw β Λ) (bondValue 2 e.val) ≤
      ∫ m, (count m e : ℝ) ∂(blueLaw hβ h).toMeasure := by
  rw [(blueLaw_count hβ h e hx hy).2,← mul_div_assoc,le_div_iff₀ (blueMass_pos hβ h)]
  exact blue_count_lower hβ d e hx hy

end Current
end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
