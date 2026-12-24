module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Avoid
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Model
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Swap
import Mathlib.Tactic

/-! Prescribed vectors on a set of sites act on the other sites through a field.
The action splits into the part inside the set and the action of the other
sites, whose coupling avoids the set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Function MeasureTheory LeeYang LayerBridge.Capacity
open Predict (action continuous_action)
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ}
  {h : V → SpinSpace N} {S : Finset V}

/-- The part of the action inside `S`. -/
def core (J : V → V → ℝ) (h : V → SpinSpace N) (S : Finset V) (a : V → SpinSpace N) : ℝ :=
  (∑ x ∈ S, ∑ z ∈ S, J x z * ⟪a x,a z⟫_ℝ) / 2 + ∑ x ∈ S, ⟪h x,a x⟫_ℝ

/-- The field on the other sites from the given field and the vectors on `S`. -/
def rest (J : V → V → ℝ) (h : V → SpinSpace N) (S : Finset V) (a : V → SpinSpace N) (x : V) :
    SpinSpace N := if x ∈ S then 0 else h x + ∑ z ∈ S, J x z • a z

omit [Fintype V] in
theorem off_apply (S : Finset V) (x y : V) :
    off J (S : Set V) x y = if x ∈ S ∨ y ∈ S then 0 else J x y := by
  simp only [off,Finset.mem_coe]

theorem action_split (hJ : ∀ x y, J x y = J y x) (S : Finset V) (a b : V → SpinSpace N) :
    action J h (fun x => if x ∈ S then a x else b x) =
      core J h S a + action (off J (S : Set V)) (rest J h S a) b := by
  let i (x : V) : ℝ := if x ∈ S then 1 else 0
  have hs (f : V → ℝ) : ∑ x ∈ S, f x = ∑ x, i x * f x := by
    simp only [i,ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  have h₁ (x z : V) : J x z * ⟪(if x ∈ S then a x else b x),(if z ∈ S then a z else b z)⟫_ℝ =
      i x * (i z * (J x z * ⟪a x,a z⟫_ℝ)) + i x * ((1 - i z) * (J x z * ⟪a x,b z⟫_ℝ)) +
        (1 - i x) * (i z * (J x z * ⟪a z,b x⟫_ℝ)) + off J (S : Set V) x z * ⟪b x,b z⟫_ℝ := by
    rw [off_apply]
    by_cases hx : x ∈ S <;> by_cases hz : z ∈ S <;>
      simp [i,hx,hz,real_inner_comm]
  have h₂ : ∑ x, ∑ z, i x * ((1 - i z) * (J x z * ⟪a x,b z⟫_ℝ)) =
      ∑ x, ∑ z, (1 - i x) * (i z * (J x z * ⟪a z,b x⟫_ℝ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    rw [hJ z x]
    ring
  have h₃ (x : V) : ⟪h x,if x ∈ S then a x else b x⟫_ℝ =
      i x * ⟪h x,a x⟫_ℝ + (1 - i x) * ⟪h x,b x⟫_ℝ := by
    by_cases hx : x ∈ S <;> simp [i,hx]
  have h₄ (x : V) : ⟪rest J h S a x,b x⟫_ℝ = (1 - i x) * ⟪h x,b x⟫_ℝ +
      ∑ z, (1 - i x) * (i z * (J x z * ⟪a z,b x⟫_ℝ)) := by
    by_cases hx : x ∈ S
    · simp [rest,i,hx]
    · rw [rest,ite_eq_right hx,inner_add_left,sum_inner,hs]
      simp [i,hx,real_inner_smul_left]
  have h₅ : ∑ x ∈ S, ∑ z ∈ S, J x z * ⟪a x,a z⟫_ℝ =
      ∑ x, ∑ z, i x * (i z * (J x z * ⟪a x,a z⟫_ℝ)) := by
    rw [hs]
    exact Finset.sum_congr rfl fun x _ => by rw [hs,Finset.mul_sum]
  simp only [action,core,h₁,h₃,h₄,h₅,hs fun x => ⟪h x,a x⟫_ℝ,Finset.sum_add_distrib,h₂]
  ring

/-- The vectors of a spin configuration. -/
def vectors (σ : V → Spin N) (x : V) : SpinSpace N := (σ x).val

omit [Fintype V] in
theorem vectors_splice (S : Finset V) (η σ : V → Spin N) :
    vectors (splice S η σ) = fun x => if x ∈ S then vectors σ x else vectors η x := by
  funext x
  by_cases hx : x ∈ S <;> simp [vectors,splice,hx]

theorem action_splice (hJ : ∀ x y, J x y = J y x) (S : Finset V) (η σ : V → Spin N) :
    action J h (vectors (splice S η σ)) =
      core J h S (vectors σ) + action (off J (S : Set V)) (rest J h S (vectors σ)) (vectors η) := by
  rw [vectors_splice,action_split hJ]

omit [Fintype V] [DecidableEq V] in
theorem continuous_vectors : Continuous (vectors (V := V) (N := N)) :=
  continuous_pi fun x => continuous_subtypeVal.comp (continuous_apply x)

omit [Fintype V] in
theorem continuous_splice (S : Finset V) :
    Continuous fun p : (V → Spin N) × (V → Spin N) => splice S p.1 p.2 := by
  refine continuous_pi fun x => ?_
  by_cases hx : x ∈ S
  · simp only [splice,ite_eq_left hx]
    exact (continuous_apply x).comp continuous_snd
  · simp only [splice,ite_eq_right hx]
    exact (continuous_apply x).comp continuous_fst

/-- Integrate the sites outside `S` before the sites of `S`. -/
theorem integral_splice (S : Finset V) {f : (V → Spin N) → ℝ} (hf : Continuous f) :
    (∫ σ, f σ ∂prior V N) = ∫ σ, ∫ η, f (splice S η σ) ∂prior V N ∂prior V N := by
  let g (p : (V → Spin N) × (V → Spin N)) := f p.1
  have hg : Continuous g := hf.comp continuous_fst
  have hs := splice_preserving (N := N) S
  have hi : Integrable (fun p : (V → Spin N) × (V → Spin N) => f (splice S p.1 p.2))
      ((prior V N).prod (prior V N)) :=
    (hf.comp (continuous_splice S)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₁ : (∫ p, g p ∂(prior V N).prod (prior V N)) = ∫ σ, f σ ∂prior V N := by
    rw [integral_prod _ (hg.integrable_of_hasCompactSupport (.of_compactSpace _))]
    exact integral_congr_ae (.of_forall fun σ => by
      simp only [g,integral_const,probReal_univ,one_smul])
  rw [← h₁]
  refine Eq.trans ?_ (integral_prod_symm _ hi)
  have h₂ := integral_map hs.aemeasurable (f := g) hg.aestronglyMeasurable
  rw [hs.map_eq] at h₂
  exact h₂

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
