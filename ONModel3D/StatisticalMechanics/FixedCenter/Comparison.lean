module

public import ONModel3D.StatisticalMechanics.FixedCenter.Test
public import ONModel3D.StatisticalMechanics.FixedCenter.Response
public import ONModel3D.StatisticalMechanics.FixedCenter.BoxGraph
public import ONModel3D.StatisticalMechanics.FixedCenter.Derivative

/-! Monotonicity of both tests (1) under a nonnegative field in the first
direction. The field can be raised on an arbitrary subset, including all
vertices outside a smaller box. See center-plane/twoblock.md, lines 17–30. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Radial
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {A : Finset (Fin N)} {V : Type}

variable {D : Split A i j} {β b t : ℝ} {Λ Ω : Finset Site}

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialComparison

theorem positive_test {E : Type} [Fintype V] [Fintype E]
    {S : Graph V E} {ν : Measure (V → Spin N)} {c : ℝ}
    (h : Density D S ν 1 c) (hp : Ordered D.P) (hq : Ordered D.Q)
    (ht : t ∈ Set.Icc (-1:ℝ) 1) (p q : Letters V) (x : V) :
    Positive ν 1 (test D t p q) (fun η => (η x).val i) := by
  have hm : Monotone (S.conditional D.P D.Q (score t p q)) := by
    intro u v huv
    rw [conditional_score,conditional_score]
    exact contrast_mono ht (hp.response_mem S.x S.y S.hJ S.hh p v)
      (hq.response_mem S.x S.y S.hK S.hg q (otherBlock u))
      (hp.monotone_response S.x S.y S.hJ S.hh p huv)
      (hq.monotone_response S.x S.y S.hK S.hg q (antitone_otherBlock huv))
  have he := h.positive (continuous_score t p q) (Radial.continuous_spin x) hm
    (S.monotone_spin D.P D.Q x) (fun u => conditional_comparison S D.P D.Q t p q u hp hq ht x)
  simp only [Radial.spin, Function.comp_apply, D.fst] at he
  exact he

def base (b : ℝ) (i : Fin N) : Site → SpinSpace N :=
  fun _ => b • EuclideanSpace.single i (1:ℝ)

theorem monotone_box (D : Split A i j) (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (s : Finset ↥Ω) {F : Pattern N Ω → ℝ} (hF : Continuous F)
    (hf : ∀ {E : Type} [Fintype E] {S : Graph ↥Ω E}
      {ν : Measure (Pattern N Ω)} {c : ℝ}, Density D S ν 1 c →
        ∀ x : ↥Ω, Positive ν 1 F (fun η => (η x).val i)) :
    MonotoneOn (fun t : ℝ => ∫ η, F η ∂(patternLaw β Ω (base b i)).toMeasure.tilted
      (fun η => t * ∑ k ∈ s, (η k).val i)) (Set.Ici 0) := by
  refine monotone_tilted_sum_of_positive (patternLaw β Ω (base b i)).toMeasure s
    (H := fun (x : ↥Ω) (η : Pattern N Ω) => (η x).val i) (F := F)
    (fun x _ => (EuclideanSpace.proj i).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply x))) hF ?_
  intro t ht z _
  classical
  let v (k : ↥Ω) := if k ∈ s then t else 0
  have hv : 0 ≤ v := fun k => by
    simp only [v, Pi.zero_apply]
    split <;> first | exact ht | exact le_rfl
  obtain ⟨S,C,h⟩ := box_density D Ω hβ hb hv
  have he : (fun η : Pattern N Ω => ∑ a, v a * (η a).val i) =
      fun η => t * ∑ k ∈ s, (η k).val i := by
    funext η
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ s) (f := fun a => v a * (η a).val i)
      (fun a _ ha => by simp [v,ha])]
    exact Finset.sum_congr rfl fun a ha => by simp [v,ha]
  rw [he] at h
  exact hf h z

theorem monotone_test (hp : Ordered D.P) (hq : Ordered D.Q) (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (ht : t ∈ Set.Icc (-1:ℝ) 1) (p q : Letters ↥Ω) (s : Finset ↥Ω) :
    MonotoneOn (fun r : ℝ => ∫ η, test D t p q η ∂(patternLaw β Ω (base b i)).toMeasure.tilted
      (fun η => r * ∑ k ∈ s, (η k).val i)) (Set.Ici 0) :=
  monotone_box D hβ hb s (continuous_test D t p q) (fun h => positive_test h hp hq ht p q)

theorem monotone_spin (D : Split A i j) (hβ : 0 ≤ β) (hb : 0 ≤ b) (x : ↥Ω) (s : Finset ↥Ω) :
    MonotoneOn (fun r : ℝ => ∫ η, (η x).val i ∂(patternLaw β Ω (base b i)).toMeasure.tilted
      (fun η => r * ∑ k ∈ s, (η k).val i)) (Set.Ici 0) :=
  monotone_box D hβ hb s ((EuclideanSpace.proj i).continuous.comp
    (continuous_subtypeVal.comp (continuous_apply x))) (fun h => h.spin x)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
end
