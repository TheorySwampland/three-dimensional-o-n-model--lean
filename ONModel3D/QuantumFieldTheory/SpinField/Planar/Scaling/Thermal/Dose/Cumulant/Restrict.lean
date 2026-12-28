module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Group

/-! Removing inert slots from the corrected word. This lets both
magnetic positions take part in the grouping and the neighbor radii,
without introducing a vacuum cumulant containing a magnetic slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant

open StatisticalMechanics.PhaseDiagram (LatticeBond)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
open Finset Forest

variable {I J : Type} [DecidableEq I] [DecidableEq J]
  {Q : I → Prop} [DecidablePred Q] {B : Finset I}
  {k : Series I ℝ} {t u : I → ℝ}

private theorem wick_congr_slots (h : ∀ i ∈ B, t i = u i) :
    wick k t B = wick k u B :=
  Series.mul_congr (fun _ hs => prod_congr rfl fun i hi => h i (hs hi)) fun _ _ => rfl

private theorem cross_restrict [Fintype I] (k : Series I ℝ) (Q : I → Prop) [DecidablePred Q] :
    cross (fun i => decide (Q i)) (restrict Q k) = 0 := by
  ext A
  simp only [cross,restrict, Series.cut, Series.zero_apply]
  split_ifs with h hQ <;> try rfl
  exact (h fun i hi j hj => by simp [hQ i hi,hQ j hj]).elim

theorem wick_restrict [Fintype I] (k : Series I ℝ) (t : I → ℝ) (Q : I → Prop) [DecidablePred Q]
    (B : Finset I) :
    wick (restrict Q k) (fun i => if Q i then t i else 1) B = wick k t (B.filter Q) := by
  let v := fun i => if Q i then t i else 1
  have h1 : wick (restrict Q k) v (B.filter Q) = wick k t (B.filter Q) := by
    refine Eq.trans (wick_congr_slots fun i hi => ite_eq_left (mem_filter.mp hi).2) ?_
    exact wick_congr _ fun _ hA _ => ite_eq_left fun i hi => (mem_filter.mp (hA hi)).2
  have h2 : wick (restrict Q k) v (B.filter fun i => ¬ Q i) = 1 := by
    let w : I → ℝ := fun _ => 1
    have he : wick (0 : Series I ℝ) w (B.filter fun i => ¬ Q i) = 1 := by
      simp [wick,expo_zero,power,w]
    refine Eq.trans (wick_congr_slots (u := w) fun i hi => ite_eq_right (mem_filter.mp hi).2)
      (Eq.trans ?_ he)
    refine wick_congr _ fun A hA h => ?_
    obtain ⟨i,hi⟩ := h
    exact ite_eq_right fun hQ => (mem_filter.mp (hA hi)).2 (hQ i hi)
  have hs := prod_wick (fun i => decide (Q i)) (restrict Q k) v B
  rw [cross_restrict,expo_zero,mul_one,groups,Fintype.prod_bool] at hs
  simp only [decide_eq_true_eq, decide_eq_false_iff_not,h1,h2,mul_one] at hs
  exact hs.symm

theorem corrected_map (ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2))
    (T : ℕ → ℝ) (M R K : ℕ) (x : I → LatticeBond) (B : Finset J)
    (φ : J ↪ I) (σ : SpinConfiguration 2) :
    corrected ν T M R K x (B.map φ) σ = corrected ν T M R K (x ∘ φ) B σ := by
  unfold corrected
  refine (congrFun (pull_wick φ _ _) B).trans (wick_congr _ fun S _ hs => ?_)
  simp only [pull,truncate,Series.cut,card_map,block,cumul_apply,
    cumulant_map (mean ν) φ _ hs]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant
end
