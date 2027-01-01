module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Stride
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A common recurrence in the forward shift places all the low readings in a fixed finite dimensional subspace modulo the common null space. No finite dimensionality of the space of graph measures is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Filter Finset Module
open scoped Topology Classical


variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : List ℝ} {x : ℕ → E} {g : I → E →ₗ[ℝ] ℝ}

theorem finite_low (h : ∀ i, kill l (g i ∘ x) = 0) :
    ∃ U : Submodule ℝ E, FiniteDimensional ℝ U ∧
      ∀ n, ∃ y : U, ∀ i, g i (x n) = g i y := by
  induction l generalizing x with
  | nil =>
    refine ⟨⊥,inferInstance,fun n => ⟨0,fun i => ?_⟩⟩
    exact (congrFun (h i) n).trans (map_zero (g i)).symm
  | cons c l ih =>
    have hs (i) : kill l (g i ∘ diff c x) = 0 := by
      have he : g i ∘ diff c x = diff c (g i ∘ x) := by
        funext n
        simp only [Function.comp_apply,diff,map_sub,map_smul]
      rw [he]
      exact h i
    obtain ⟨U,hU,hv⟩ := ih hs
    let W := U ⊔ Submodule.span ℝ {x 0}
    let _ := hU
    refine ⟨W,inferInstance,?_⟩
    intro n
    induction n with
    | zero =>
      have hw : x 0 ∈ W := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      exact ⟨⟨_,hw⟩,fun _ => rfl⟩
    | succ n hn =>
      obtain ⟨z,hz⟩ := hv n
      obtain ⟨y,hy⟩ := hn
      refine ⟨⟨(z:E)+c • (y:E),W.add_mem (Submodule.mem_sup_left z.property)
        (W.smul_mem c y.property)⟩,fun i => ?_⟩
      change g i (x (n+1)) = g i ((z:E)+c • (y:E))
      rw [map_add,map_smul,← hz,← hy,diff,map_sub,map_smul,sub_add_cancel]

theorem exact_low {r : ℝ} {d : ℕ} {f : I → ℕ → E →ₗ[ℝ] ℝ}
    (hr : 0 < r) (hd : 0 < d) (hl : ∀ c ∈ l, r⁻¹ ≤ c)
    (h : ∀ i, kill l (g i ∘ x) = 0)
    (hu : ∀ i y, Tendsto (fun n => f i n y) atTop (𝓝 (g i y)))
    (hn : ∀ i, ∀ᶠ n in atTop, ∀ y, (∀ j, g j y = 0) → f i n y = 0)
    (ht : ∀ i, Tendsto (fun n => r^(d*n) * f i n (x (d*n))) atTop (𝓝 0)) :
    ∀ i j, g i (x j) = 0 := by
  obtain ⟨U,hU,hx⟩ := finite_low h
  let _ := hU
  choose y hy using hx
  let z (n) := r^(d*n) • y (d*n)
  let f' (i : I) (n : ℕ) := (f i n).comp U.subtype
  let g' (i : I) := (g i).comp U.subtype
  have hz (i) : Tendsto (fun n => f' i n (z n)) atTop (𝓝 0) := by
    refine (ht i).congr' ?_
    filter_upwards [hn i] with n he
    have hw := he (x (d*n) - y (d*n)) (fun j => by rw [map_sub,hy,sub_self])
    rw [map_sub,sub_eq_zero] at hw
    change _ = f i n (r^(d*n) • (y (d*n) : E))
    rw [map_smul,smul_eq_mul,hw]
  have hz' := quotient_motion (g := g') (f := f') (fun i y => hu i y)
    (fun i => (hn i).mono fun n hn y hy => hn _ hy) hz
  intro i j
  refine congrFun (normalized_zero hr hl (h i) hd ?_) j
  refine (hz' i).congr fun n => ?_
  change g i (r^(d*n) • (y (d*n) : E)) = r^(d*n) * g i (x (d*n))
  rw [map_smul,smul_eq_mul,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
