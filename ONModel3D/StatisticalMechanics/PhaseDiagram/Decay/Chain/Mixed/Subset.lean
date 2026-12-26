module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Number

/-! The row contraction expressed on a labelled subset, in the units of
`Selector.Circle.word`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {m n R : ℕ} {f : Fin n → Fin N → ℝ} {s D : Finset (Fin n)} {k : Fin n}
  {p : Fin n → Space} {a : Fin 3}

theorem number_collection (e : Fin m ≃ ↥s) (f : Fin n → Fin N → ℝ) (p : Fin n → Space)
    (v : Fin N → ℝ) (u : Space) (hD : D ⊆ s) :
    collection i j ν R v u (flags e D) (number e f) (number e p) =
      (∑ l ∈ s \ D, skew i v (f l) * ‖u - p l‖⁻¹ *
        Circle.word i j ν R f (fun k => corner R (p k)) (s.erase l) D) +
      coefficient i j ν R * ∑ l ∈ D, skew i v (f l) * ‖u - p l‖⁻¹ *
        Circle.word i j ν R f (fun k => corner R (p k)) s (D.erase l) := by
  let x (l) := corner R (p l)
  let A (l) := ‖u - p l‖⁻¹ * (multiplier i j ν R (decide (l ∈ D)) v (f l) *
    if l ∈ D then mean i j ν R (labels f x s (D.erase l)) else mean i j ν R (labels f x (s.erase l) D))
  have h1 : collection i j ν R v u (flags e D) (number e f) (number e p) =
      ∑ l ∈ s, A l := by
    rw [collection,Finset.sum_subtype s (p := fun k => k ∈ s) (fun k => Iff.rfl)]
    refine Fintype.sum_equiv e _ _ fun l => ?_
    rw [return_one]
    rfl
  rw [h1,← Finset.sum_sdiff hD,Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l hl => ?_) (Finset.sum_congr rfl fun l hl => ?_)
  · have h2 := (Finset.mem_sdiff.mp hl).2
    have h3 : D ⊆ s.erase l := fun r hr => Finset.mem_erase.mpr
      ⟨fun eq => h2 (eq ▸ hr),hD hr⟩
    simp only [A,ite_eq_right h2,mean_labels _ _ _ _ _ _ h3,multiplier,decide_eq_true_eq,x]
    ring
  · have h3 := (Finset.erase_subset l D).trans hD
    simp only [A,ite_eq_left hl,mean_labels _ _ _ _ _ _ h3,multiplier,decide_eq_true_eq,x]
    ring

theorem subset_rule (e : Fin m ≃ ↥(s.erase k)) (hD : D ⊆ s) (hk : k ∈ s \ D)
    (hr : Rule i j ν (f k) (p k) (flags e D) (number e f) (number e p)) :
    Tendsto (fun R => Circle.word i j ν R f (fun l => corner R (p l)) s D -
      Circle.pulled i j ν R f p (fun l => corner R (p l)) s D k) atTop (𝓝 0) := by
  obtain ⟨hks,hkD⟩ := Finset.mem_sdiff.mp hk
  have hd : D ⊆ s.erase k := fun l hl => Finset.mem_erase.mpr
    ⟨fun eq => hkD (eq ▸ hl),hD hl⟩
  have he : s.erase k \ D = (s \ D).erase k := by
    ext l
    simp only [Finset.mem_sdiff,Finset.mem_erase,and_assoc]
  refine hr.congr fun R => ?_
  rw [number_collection e f p _ _ hd,he,Circle.pulled,← mean_labels _ _ _ _ _ _ hD,
    mean_perm (labels_erase _ _ _ hks),mean_perm ((number_perm e f p D R).cons _)]
  simp [hkD,leg]

theorem Context.pull_low (H : Context i j β ν)
    (hf : Admissible i f D) (ha : ∀ k l, k ≠ l → p k a ≠ p l a)
    (hD : D ⊆ s) (hb : D.card ≤ 2) (hk : k ∈ s \ D) :
    Tendsto (fun R => Circle.word i j ν R f (fun l => corner R (p l)) s D -
      Circle.pulled i j ν R f p (fun l => corner R (p l)) s D k) atTop (𝓝 0) := by
  let e := (s.erase k).equivFin.symm
  have hd : D ⊆ s.erase k := fun l hl => Finset.mem_erase.mpr
    ⟨fun eq => (Finset.mem_sdiff.mp hk).2 (eq ▸ hl),hD hl⟩
  refine subset_rule e hD hk (H.rule_low (hf.1 k) (flags_good e hf) (a := a)
    (by rwa [flags_card e hd]) (fun l m hlm => ?_) (fun l => ?_))
  · exact ha _ _ (fun he => hlm (e.injective (Subtype.ext he)))
  · exact ha _ _ (Finset.ne_of_mem_erase (e l).property).symm

theorem Context.low (H : Context i j β ν) : Circle.Low i j ν := by
  refine ⟨fun n f p s D k hf hg ha hD hb hk => ?_,ordinary_floor H.state H.ne H.free⟩
  exact H.pull_low ⟨hf,hg⟩ (a := 0) (fun l m hlm => ha l m hlm 0) hD hb hk


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
