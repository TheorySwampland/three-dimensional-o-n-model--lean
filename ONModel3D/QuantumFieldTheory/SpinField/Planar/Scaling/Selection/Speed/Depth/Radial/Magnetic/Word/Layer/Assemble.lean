module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Read

/-! Assemble magnetic coefficients only where the graph is valid at
the current depth. The same coarse threshold works for every degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer

open Filter Network Meet.Weight
open scoped Topology
open Finset Real

variable {σ Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter σ} {Λ : Ω → ℝ} {A : σ → ℝ} {N : σ → ℕ}
    {S : Space Ω (Table.Map Ω) ℝ} {C H : ℝ}
    {p : σ → ℕ → Ω → FormalMultilinearSeries ℝ X ℝ}
    {v : σ → ℕ → FormalMultilinearSeries ℝ X (Table.Map Ω)}

/-- All graph labels retained at this depth. -/
def region (Λ : Ω → ℝ) (a C : ℝ) (j : ℕ) :=
  {t : Ω | Λ t ≤ a ∧ start C (Λ t) ≤ j}

theorem measurable_region (hΛ : Measurable Λ) (a C : ℝ) (j : ℕ) :
    MeasurableSet (region Λ a C j) := by
  simp only [region,start,Nat.ceil_le]
  exact (measurableSet_le hΛ measurable_const).inter (measurableSet_le
    ((measurable_const.add hΛ).const_mul C) measurable_const)

/-- A coarse estimate for the weighted scalar coefficients. -/
def Crude (l : Filter σ) (Λ : Ω → ℝ) (A : σ → ℝ) (N : σ → ℕ)
    (p : σ → ℕ → Ω → FormalMultilinearSeries ℝ X ℝ) (C H : ℝ) : Prop :=
  ∀ i, ∀ ε > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ᶠ s in l, ∀ t, Λ t ≤ A s →
    ∀ j ∈ Icc (start C (Λ t)) (N s), ‖p s j t i‖ ≤ K * exp (H * Λ t + ε * j)

/-- All admissible graphs use the same scalar array before assembly. -/
def Matches (l : Filter σ) (S : Space Ω (Table.Map Ω) ℝ) (A : σ → ℝ) (N : σ → ℕ)
    (p : σ → ℕ → Ω → FormalMultilinearSeries ℝ X ℝ)
    (v : σ → ℕ → FormalMultilinearSeries ℝ X (Table.Map Ω)) (C : ℝ) : Prop :=
  ∀ i, ∀ᶠ s in l, ∀ t, S.size t ≤ A s → ∀ j ∈ Icc (start C (S.size t)) (N s),
    (S.degree X i).read t (v s j i) = p s j t i

theorem Matches.rough (h : Matches l S A N p v C) (hp : Crude l S.size A N p C H) (i : ℕ) :
    Rough l (S.degree X i) A N (fun s j => v s j i) C H := by
  intro ε hε
  obtain ⟨K,hK,h'⟩ := hp i ε hε
  refine ⟨K,hK,?_⟩
  filter_upwards [h i,h'] with s hs hb t ht j hj
  rw [hs t ht j hj]
  exact hb t ht j hj

theorem assemble (hΛ : ∀ t, 0 ≤ Λ t) (hm : Measurable Λ)
    (hH : 0 ≤ H) (hp : Crude l Λ A N p C H)
    (hb : ∀ i, ∀ᶠ s in l, ∀ j ≤ N s, ∀ x, Measurable
      ((region Λ (A s) C j).indicator (fun t => p s j t i x))) :
    ∃ v, Matches l (space Λ hΛ hm) A N p v C := by
  classical
  let S := space Λ hΛ hm
  let P := fun s j i (f : Coeff X (Table.Map Ω) i) =>
    ∀ t, (S.degree X i).read t f = (region Λ (A s) C j).indicator (fun t => p s j t i) t
  let v := fun s j i => if h : ∃ f, P s j i f then h.choose else 0
  refine ⟨v,fun i => ?_⟩
  obtain ⟨K,hK,h⟩ := hp i 1 one_pos
  filter_upwards [hb i,h] with s hs hf t ht j hj
  have hj' := mem_Icc.mp hj
  have haux : ∃ f, P s j i f := by
    refine represent_on Λ hΛ hm _ _ (hs j hj'.2) (K := K * exp (H * A s + 1 * j))
      (mul_nonneg hK (exp_pos _).le) ?_
    intro u hu
    exact (hf u hu.1 j (mem_Icc.mpr ⟨hu.2,hj'.2⟩)).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_left hu.1 hH) le_rfl)) hK)
  have he : P s j i (v s j i) := by
    rw [show v s j i = haux.choose from dite_eq_left haux]
    exact haux.choose_spec
  exact (he t).trans (Set.indicator_of_mem (show t ∈ region Λ (A s) C j from ⟨ht,hj'.1⟩) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer
end
