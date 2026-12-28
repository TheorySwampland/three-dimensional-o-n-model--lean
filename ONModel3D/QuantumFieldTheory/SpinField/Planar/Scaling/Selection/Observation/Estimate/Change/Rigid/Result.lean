module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.Compare

/-! # Total rigid motion tested by a marked magnetic word -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Posterior
open Mesh.Chain (MeanAbs observedTable Jet Potential)
open Mesh.Chain.Detector (joint)
open Mesh.Root (Trim Nets)
open Response.Probe (Sample Bounds normal unitMixed)
open Equator.Trace.Source.Local
open Stress.Fixed.Construction.Response
open Response.Price (centerTV motionSlots dimension_le card_le_dimension Slot slot_probe slot_bracket)

variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law}
    {T : Grid.Table I} {U : Grid.Table J} {e : J ↪ I}
    {b : Spacing} {u : Set (Point 2)} {h a B m D R w E G : ℝ} {n ρ : ℕ}
    {η : Fin ρ ↪ I × Fin 2}

open Mesh.Chain

variable {V : Jet} {H : Potential} {C K F : ℝ}

theorem Design.short_vertex (ht : Design T ν b u η h a B m D R w E G)
    (h₂ : ∀ j p q, |vertexChain V (T.pos j) (probe p) (probe q)| ≤ C)
    (j : I) (hj : T.pos j ∈ u) :
    MeanAbs (joint ν I).toMeasure (vertexTerm ν T V η m j)
      (36 * C * (shiftPrice h a B m ρ D R E + G)) := by
  obtain ⟨J, hJ, U, e, rfl, hc, W, hp, _⟩ := ht.fitted j hj
  exact vertex_of_trim W U.root (h₂ _) (ht.pairRow_gap hc hj) (hp _)

theorem Design.short_edge (ht : Design T ν b u η h a B m D R w E G)
    (h₃ : ∀ j k p q r, |edgeChain V H (T.pos j) (T.pos k) (probe p) (probe q) (probe r)| ≤ C)
    (j k : I) (hjk : j ≠ k)
    (ha : T.pos j ∈ u ∨ T.pos k ∈ u)
    (hd : Chain.close T w 2 ![j,k]) :
    MeanAbs (joint ν I).toMeasure (edgeTerm ν T V H η m j k)
      (216 * C * (shiftPrice h a B m ρ D R E + G)) := by
  have hl : ∃ l : Fin 2, T.pos (![j,k] l) ∈ u := by
    rcases ha with h' | h'
    · exact ⟨0,h'⟩
    · exact ⟨1,h'⟩
  obtain ⟨l, hl⟩ := hl
  obtain ⟨J, hJ, U, e, he, hc, W, _, hh⟩ := ht.fitted _ hl
  have hs (i : Fin 2) : ![j,k] i ∈ Set.range e := by
    apply hc.trim.covers
    change Critical.Interaction.radius (T.pos (![j,k] i) - T.pos (e U.root)) ≤ 100 * w
    rw [← he]
    exact (hd i l).trans (by linarith only [ht.width])
  have hr : j = e U.root ∨ k = e U.root := by
    fin_cases l
    · exact .inl he
    · exact .inr he
  rw [he] at hl
  obtain ⟨p, hp⟩ := (show j ∈ Set.range e from hs 0)
  obtain ⟨q, hq⟩ := (show k ∈ Set.range e from hs 1)
  subst j
  subst k
  have hpq : p ≠ q := fun eq => hjk (congrArg e eq)
  have hroot : p = U.root ∨ q = U.root := hr.imp (fun h => e.injective h) (fun h => e.injective h)
  exact edge_of_trim W p q hpq (h₃ _ _)
    (ht.tripleRow_gap hc hl p q hroot) (hh _ _ hpq)


/-- The total motion uses the full marked sample throughout. Only a
root at an active point needs a small table with ordered derivatives. -/
theorem bound (ht : Design T ν b u η h a B m D R w E G) (hG : 0 ≤ G) (hC : 0 ≤ C)
    (hH : ∀ x y, H y x = -H x y)
    (hv : ∀ j, T.pos j ∉ u → V (T.pos j) = 0)
    (hh : ∀ j k, T.pos j ∉ u → T.pos k ∉ u → H (T.pos j) (T.pos k) = 0)
    (h₂ : ∀ j p q, |vertexChain V (T.pos j) (probe p) (probe q)| ≤ C)
    (h₃ : ∀ j k p q r, |edgeChain V H (T.pos j) (T.pos k) (probe p) (probe q) (probe r)| ≤ C) :
    MeanAbs (joint ν I).toMeasure (fun p => Report.motionError ν T V H p * Report.mark T η m p)
      (144 * D ^ 2 * C * (shiftPrice h a B m ρ D R E + G)) := by
  have hE := add_nonneg ht.shift_nonneg hG
  have hp (j : I) : MeanAbs (joint ν I).toMeasure (vertexTerm ν T V η m j)
      (36 * C * (shiftPrice h a B m ρ D R E + G)) := by
    by_cases hj : T.pos j ∈ u
    · exact ht.short_vertex h₂ j hj
    refine (MeanAbs.zero (by positivity)).congr ?_
    intro p
    rw [vertexTerm, (observedTable T ν p).pair_defect j (vertex_pair _ _)]
    simp only [vertexChain, hv j hj, first_zero, zero_mul, Finset.sum_const_zero]
  have he (j k : I) : MeanAbs (joint ν I).toMeasure (edgeTerm ν T V H η m j k)
      (216 * C * (shiftPrice h a B m ρ D R E + G)) := by
    by_cases hjk : j = k
    · subst k
      refine (MeanAbs.zero (by positivity)).congr ?_
      intro p
      rw [edgeTerm, (observedTable T ν p).triple_defect j j (edge_triple _ _ _ _)]
      simp only [edgeChain_diag V hH, zero_mul, Finset.sum_const_zero]
    by_cases hx : T.pos j ∈ u ∨ T.pos k ∈ u
    · by_cases hc : Chain.close T w 2 ![j,k]
      · exact ht.short_edge h₃ j k hjk hx hc
      exact (edge_of_row j k (h₃ j k) (ht.tripleRow_far j k hx hc)).mono
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hG) (by positivity))
    obtain ⟨hj,hk⟩ := not_or.mp hx
    refine (MeanAbs.zero (by positivity)).congr ?_
    intro p
    rw [edgeTerm, (observedTable T ν p).triple_defect j k (edge_triple _ _ _ _)]
    simp only [edgeChain, meanPair, hv j hj, hv k hk, hh j k hj hk, zero_add, smul_zero,
      second_zero, zero_mul, sub_zero, Finset.sum_const_zero]
  have hp' := MeanAbs.sum (u := fun p j => vertexTerm ν T V η m j p) hp
  have he' := MeanAbs.sum (u := fun p j => ∑ k, edgeTerm ν T V H η m j k p)
    (fun j => MeanAbs.sum (u := fun p k => edgeTerm ν T V H η m j k p) (he j))
  refine ((hp'.add (he'.div two_pos)).mono ?_).congr ?_
  · have hd := (card_le_dimension _).trans ht.dimension
    have hD := ht.size
    have hx := hd.trans (show D ≤ D ^ 2 by nlinarith)
    have hy := pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2
    rw [← mul_assoc (Fintype.card I : ℝ) (Fintype.card I : ℝ), ← sq]
    refine (add_le_add (mul_le_mul_of_nonneg_right hx (by positivity))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hy (by positivity))
        zero_le_two)).trans_eq ?_
    ring
  intro p
  simp only [Report.motionError, Table.pairError, Table.tripleError, add_mul,
    div_mul_eq_mul_div, Finset.sum_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid
end
