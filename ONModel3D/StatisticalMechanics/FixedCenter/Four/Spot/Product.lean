module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Lift
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Product

/-! A uniform change-of-measure bound on one coordinate passes to the whole independent sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot

open Finset MeasureTheory PhaseDiagram LeeYang
open Four.Stream
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ C R b s h δ y θ : ℝ}
variable (G : Graph N V E)

section
variable {I X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {f : X → X} {μ : Measure X} {ν : Measure Y} {c : ℝ≥0∞}

theorem measurable_single [DecidableEq I] (i : I) (hf : Measurable f) :
    Measurable (single i f) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases h : j = i
  · simp only [single,ite_eq_left h]
    exact hf.comp (measurable_pi_apply j)
  · simp only [single,ite_eq_right h]
    exact measurable_pi_apply j

theorem map_single [DecidableEq I] [Fintype I] [Nonempty X] [SigmaFinite μ]
    (i : I) (hf : Measurable f) (hc : c ≠ ⊤) (ha : μ.map f ≤ c • μ) :
    (Measure.pi fun _ : I => μ).map (single i f) ≤ c • (Measure.pi fun _ : I => μ) := by
  let g (j : I) := if j = i then f else id
  let a (j : I) := if j = i then c else 1
  have hm (j) : Measurable (g j) := by
    unfold g
    split_ifs <;> first | assumption | exact measurable_id
  have hn (j) : a j ≠ ⊤ := by unfold a; split_ifs <;> simp [hc]
  have he (j) : μ.map (g j) ≤ a j • μ := by
    unfold g a
    split_ifs
    · exact ha
    · simp
  have hp := Elevate.map_pi_le (μ := fun _ => μ) hm hn he
  have eq : (fun x j => g j (x j)) = single i f := by
    funext x j
    simp only [g,single,ite_apply,id_eq]
  simpa only [eq,a,prod_ite_eq',ite_eq_left (mem_univ i)] using hp

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem map_left (ν : Measure Y) [IsProbabilityMeasure ν]
    (hf : Measurable f) (ha : μ.map f ≤ c • μ) :
    (μ.prod ν).map (Prod.map f id) ≤ c • μ.prod ν := by
  have h := Measure.prod_mono ha (le_refl ν)
  rw [Measure.prod_smul_left] at h
  refine (Measure.map_prod_map μ ν hf measurable_id).symm.trans_le ?_
  rw [Measure.map_id]
  exact h

theorem map_right (ν : Measure Y) [IsProbabilityMeasure ν]
    (hf : Measurable f) (ha : μ.map f ≤ c • μ) :
    (ν.prod μ).map (Prod.map id f) ≤ c • ν.prod μ := by
  have h := Measure.prod_mono (le_refl ν) ha
  rw [Measure.prod_smul_right] at h
  refine (Measure.map_prod_map ν μ measurable_id hf).symm.trans_le ?_
  rw [Measure.map_id]
  exact h

end

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot
end
