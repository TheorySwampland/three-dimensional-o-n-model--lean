module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Trace

/-! The terms of orders zero, one and two follow the corrected Wick contraction as the
lattice spacing tends to zero. No convergence of the coefficient of the chain is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Filter MeasureTheory Finset Selector.Circle
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.NonGaussian.Pairing (pairSum pairSum_empty)
open Tensor (corner)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {f : Fin n → Fin N → ℝ} {p : Fin n → Space} {s A D : Finset (Fin n)}

theorem low_terms (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hL : Low i j ν)
    (hα : Chain.Positive i j ν) (hf : ∀ l, ∑ a ∈ univ.erase i, f l a ^ 2 = 1)
    (hp : Apart p) (hD : D ⊆ s) (hd : D.card ≤ 2) :
    Tendsto (fun R => word i j ν R f (fun l => corner R (p l)) s D -
      contraction (edge i f p) (Chain.coefficient i j ν R) (correction i j ν R f p) s D)
        atTop (𝓝 0) := by
  let W := edge i f p
  let M (R) := word i j ν R f (fun l => corner R (p l))
  let C (R) := contraction W (Chain.coefficient i j ν R) (correction i j ν R f p)
  change Tendsto (fun R => M R s D - C R s D) _ _
  induction s using Finset.strongInductionOn generalizing D with
  | _ s ih =>
    rcases (s \ D).eq_empty_or_nonempty with he | ⟨k, hk⟩
    · have hs := (sdiff_eq_empty_iff_subset.mp he).antisymm hD
      subst s
      exact tendsto_const_nhds.congr fun R => (sub_eq_zero.mpr (correction_base i j ν R f p D)).symm
    obtain ⟨hks, hkD⟩ := mem_sdiff.mp hk
    have hs : D ⊆ s.erase k := fun a ha => mem_erase.mpr
      ⟨fun e => hkD (e ▸ ha), hD ha⟩
    have h1 : Tendsto (fun R => ∑ l ∈ (s \ D).erase k,
        W k l * (M R ((s.erase k).erase l) D - C R ((s.erase k).erase l) D)) atTop (𝓝 0) := by
      rw [← sum_const_zero (s := (s \ D).erase k)]
      refine tendsto_finsetSum _ fun l hl => ?_
      have hlD := (mem_sdiff.mp (mem_of_mem_erase hl)).2
      have hsub : D ⊆ (s.erase k).erase l := fun a ha =>
        mem_erase.mpr ⟨fun e => hlD (e ▸ ha), hs ha⟩
      simpa only [mul_zero] using (ih _ ((erase_subset _ _).trans_ssubset
        (erase_ssubset hks)) hsub hd).const_mul (W k l)
    have h2 : Tendsto (fun R => ∑ l ∈ D,
        W k l * (M R (s.erase k) (D.erase l) - C R (s.erase k) (D.erase l))) atTop (𝓝 0) := by
      rw [← sum_const_zero (s := D)]
      exact tendsto_finsetSum _ fun l _ => by
        simpa only [mul_zero] using (ih _ (erase_ssubset hks) ((erase_subset l D).trans hs)
          (card_erase_le.trans hd)).const_mul (W k l)
    obtain ⟨B, hB⟩ := hα.norm_le
    have h3 := hL.pull n f p s D k (fun l => (hf l).le) (fun l _ => hf l) hp hD hd hk
    have ht := h3.add (h1.add (Chain.tendsto_mul_zero hB h2))
    rw [add_zero, add_zero] at ht
    refine ht.congr fun R => ?_
    have he (l) (hl : l ∈ D) : correction i j ν R f p (D.erase l) = 0 :=
      correction_zero h hij R p (fun a _ => hf a) (by rw [card_erase_of_mem hl]; omega)
    have h4 : C R s D =
        (∑ l ∈ (s \ D).erase k, W k l * C R ((s.erase k).erase l) D) +
          Chain.coefficient i j ν R * ∑ l ∈ D, W k l * C R (s.erase k) (D.erase l) :=
      contraction_step edge_comm _ he hD hk
    rw [h4]
    simp only [M, W, pulled, edge, mul_sub, sum_sub_distrib]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
