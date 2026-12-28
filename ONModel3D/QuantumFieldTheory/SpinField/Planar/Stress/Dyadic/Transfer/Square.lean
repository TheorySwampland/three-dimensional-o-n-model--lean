module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.OrderedBound

/-! Measurability and square integrability of the ordered derivatives as functions of the report.
Each coincidence term is evaluated before integrating the report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Posterior

variable {I Ω : Type} [Fintype I] [TopologicalSpace Ω] [MeasurableSpace Ω]
    {x : I → Point 2} {S : I × Fin 2 → Ω → ℝ} {V : I → Label → Fin 2 → Ω → ℝ}
    {h : WindowData x S V} {ν : ProbabilityMeasure Ω} {c B : ℝ}

namespace Acceleration

variable [OpensMeasurableSpace Ω] (U : Acceleration h)

local notation "Report" => (I × Fin 2 → ℝ)

omit [Fintype I] in
theorem measurable_rate (i : I) (a b : Label) :
    Measurable (fun z : Report × Ω => U.rate z.1 i a b z.2) := by
  have hm : Measurable (fun z : Report × Ω => score S (U.second b) z.1 i a z.2) :=
    measurable_score_with (S := fun _ => S) (V := fun _ => U.second b) (y := id)
      (fun u => (h.signal u).measurable.comp measurable_snd)
      (fun k d j => (U.change k d b j).continuous.measurable.comp measurable_snd)
      measurable_pi_apply i a
  have hv (d j) : Measurable (fun z : Report × Ω => h.driven i d j z.2) :=
    (h.drive i (probe d) j).continuous.measurable.comp measurable_snd
  simp only [U.rate_eq, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  exact hm.sub (((hv a 0).mul (hv b 0)).add ((hv a 1).mul (hv b 1)))

theorem measurable_mean_rate (ν : ProbabilityMeasure Ω) (i : I) (a b : Label) :
    Measurable (fun y : Report => posterior ν S y (U.rate y i a b)) :=
  measurable_posterior_with ν (S := fun _ => S) (y := id)
    (X := fun y => U.rate y i a b) (fun u => (h.signal u).measurable.comp measurable_snd)
    measurable_pi_apply (U.measurable_rate i a b)

theorem measurable_cross (ν : ProbabilityMeasure Ω) (i k : I) (a b d : Label) :
    Measurable (fun y : Report => U.rateCross ν y i k a b d) := by
  let X := fun y => ⇑(U.rate y i a b)
  let Y := fun y => score S h.driven y k d
  have hs (u) : Measurable (fun z : Report × Ω => S u z.2) :=
    (h.signal u).measurable.comp measurable_snd
  have hy : Measurable (fun z : Report × Ω => Y z.1 z.2) :=
    measurable_score_with (S := fun _ => S) (V := fun _ => h.driven) (y := id) hs
      (fun j e l => (h.drive j (probe e) l).continuous.measurable.comp measurable_snd)
      measurable_pi_apply k d
  have h₁ := measurable_posterior_with ν (S := fun _ => S) (y := id)
    (X := fun y => X y * Y y) hs measurable_pi_apply ((U.measurable_rate i a b).mul hy)
  have h₂ := measurable_posterior_with ν (S := fun _ => S) (y := id) (X := Y)
    hs measurable_pi_apply hy
  exact h₁.sub ((U.measurable_mean_rate ν i a b).mul h₂)

variable [CompactSpace Ω]

theorem measurable_pair (ν : ProbabilityMeasure Ω) (j : I) (a b : Label) :
    Measurable (fun y : Report => (U.ordered ν y).totalPair j a b) := by
  simp_rw [U.totalPair_eq]
  exact (Finset.measurable_fun_sum _ fun i _ =>
    measurable_mixed (S := S) (V := h.driven) ν (fun u => (h.signal u).measurable)
      (fun k d t => (h.drive k (probe d) t).continuous.measurable) 2 ![i,j] ![a,b]).add
        (U.measurable_mean_rate ν j a b)

theorem measurable_triple (ν : ProbabilityMeasure Ω) (j k : I) (a b d : Label) :
    Measurable (fun y : Report => (U.ordered ν y).totalTriple j k a b d) := by
  simp_rw [U.totalTriple_eq]
  exact ((Finset.measurable_fun_sum _ fun i _ =>
    measurable_mixed (S := S) (V := h.driven) ν (fun u => (h.signal u).measurable)
      (fun k d t => (h.drive k (probe d) t).continuous.measurable) 3 ![i,j,k] ![a,b,d]).add
        (U.measurable_cross ν j k a b d)).add (U.measurable_cross ν k j a d b)

end Acceleration

namespace Acceleration

def orderedPrice (c B : ℝ) := orderedCost c B ^ 2 * Cluster.scaleCost c B

theorem orderedPrice_pos (hc : 0 < c) (hB : 1 ≤ B) : 0 < orderedPrice c B :=
  mul_pos (pow_pos (orderedCost_pos hc hB) _) (Cluster.scaleCost_pos hc hB)

omit [TopologicalSpace Ω] in
theorem square_of_report {F : (I × Fin 2 → ℝ) → ℝ}
    (hc : 0 < c) (hB : 1 ≤ B) (hS : ∀ u, Controlled ν c B (S u))
    (hm : Measurable F)
    (hf : ∀ y, |F y| ≤ orderedCost c B * Grid.dimension I * size y ^ 3) :
    Cluster.Square (ν.toMeasure.prod (Grid.noise I)) (fun z => F (output S z))
      (orderedPrice c B * Grid.dimension I ^ 10) := by
  have hs := Cluster.scale_square hc hB hS
  have hg := hm.comp (measurable_output fun u => (hS u).measurable)
  let A := orderedCost c B * Grid.dimension I
  have hl (z) : F (output S z) ^ 2 ≤ A ^ 2 * (size (output S z) ^ 3) ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf _) _
  have hu := hs.integrable.const_mul (A ^ 2)
  have hi := hu.mono_nonneg (hg.pow_const 2).aestronglyMeasurable
    (.of_forall fun _ => sq_nonneg _) (.of_forall hl)
  refine ⟨hg, hi, (integral_mono hi hu hl).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hs.le (sq_nonneg _)).trans_eq ?_
  unfold orderedPrice A
  ring

variable [OpensMeasurableSpace Ω] [CompactSpace Ω]
    (U : Acceleration h) (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (S u))
    (hd : ∀ i a j, Controlled ν c B (h.drive i (probe a) j))
    (hu : ∀ i a b j, Controlled ν c B (U.change i a b j))

include hc hB hS hd hu

theorem totalPair_square (j : I) (a b : Label) :
    Cluster.Square (ν.toMeasure.prod (Grid.noise I))
      (fun z => (U.ordered ν (output S z)).totalPair j a b)
      (orderedPrice c B * Grid.dimension I ^ 10) :=
  square_of_report hc hB hS (U.measurable_pair ν j a b)
    (fun y => U.totalPair_bound hc hB hS hd hu y j a b)

theorem totalTriple_square (j k : I) (a b d : Label) :
    Cluster.Square (ν.toMeasure.prod (Grid.noise I))
      (fun z => (U.ordered ν (output S z)).totalTriple j k a b d)
      (orderedPrice c B * Grid.dimension I ^ 10) :=
  square_of_report hc hB hS (U.measurable_triple ν j k a b d)
    (fun y => U.totalTriple_bound hc hB hS hd hu y j k a b d)

end Acceleration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation
end
