module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Match

/-! The large-table correction for long edges. Near the boundary the
two long-edge sums are compared under the same noise. No individual
smallness is required for their common part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Root.Trim
open scoped Classical

variable {I K : Type} [Fintype I] [Fintype K] {ν : Grid.Law}
    {T : Grid.Table I} {U : Grid.Table K} {e : K ↪ I} {n : ℕ} {M L E : ℝ}

local notation "μ" => ν.toMeasure.prod (Grid.noise I)

def omittedTuple (T : Grid.Table I) (ν : Grid.Law) (M : ℝ) (p : Part) (n : ℕ)
    (z : Sample I) (i : Fin n → I) : ℝ :=
  if Function.Injective i ∧ ¬close T M n i then
    ∑ b, weight n (polarization p) (T.pos ∘ i) b * derivative T ν n i b z
  else 0

theorem omitted_eq (T : Grid.Table I) (ν : Grid.Law) (M : ℝ) (p : Part)
    (n : ℕ) (z : Sample I) :
    omitted T ν (observed T z) M (affineJet (polarization p)) (affineFlux (polarization p)) n =
      (n.factorial : ℝ)⁻¹ * ∑ i, omittedTuple T ν M p n z i := by
  simp only [omitted, atTuple, coefficient_affine, omittedTuple, derivative]

theorem LongChange.added_omit (h : LongChange T U e ν M n E)
    (hT : IntegrableTable ν T) (p : Part) (hL : 1 ≤ L) (hpos : ∀ i, ‖T.pos i‖ ≤ L)
    (hE : 0 ≤ E) (i : Fin n → I)
    (hi : i ∉ Set.range (fun j : Fin n → K => e ∘ j)) :
    MeanAbs μ (fun z => omittedTuple T ν M p n z i)
      (Fintype.card (Fin n → Label) * (4096 * L ^ 3 * E)) := by
  by_cases hh : Function.Injective i ∧ ¬close T M n i
  · have hu : ∃ t, i t ∉ Set.range e := by
      by_contra! hno
      choose j hj using hno
      exact hi ⟨j, funext hj⟩
    simp only [omittedTuple, ite_eq_left hh]
    apply MeanAbs.sum
    intro b
    have hm : MeanAbs μ (derivative T ν n i b) E :=
      ⟨hT n i b, h.added i hh.1 hh.2 hu b⟩
    exact hm.mul (weight_bound n p hL (fun j => hpos (i j)) b)
  simp only [omittedTuple, ite_eq_right hh]
  exact MeanAbs.zero (by have := zero_le_one.trans hL; positivity)

theorem LongChange.retained_omit (h : LongChange T U e ν M n E)
    (hT : IntegrableTable ν T) (hU : IntegrableTable ν U)
    (hy : ∀ j, U.pos j = T.pos (e j))
    (p : Part) (hL : 1 ≤ L) (hpos : ∀ i, ‖T.pos i‖ ≤ L)
    (hE : 0 ≤ E) (j : Fin n → K) :
    MeanAbs μ (fun z => omittedTuple T ν M p n z (e ∘ j) -
      omittedTuple U ν M p n (restrict e z) j)
      (Fintype.card (Fin n → Label) * (4096 * L ^ 3 * E)) := by
  have hx : U.pos ∘ j = T.pos ∘ e ∘ j := funext fun t => hy (j t)
  by_cases hh : Function.Injective j ∧ ¬close U M n j
  · simp only [omittedTuple, ite_eq_left hh, ite_eq_left ((old_far hy j).mpr hh),
      hx, ← Finset.sum_sub_distrib, ← mul_sub]
    apply MeanAbs.sum
    intro b
    have hm : MeanAbs μ (fun z => derivative T ν n (e ∘ j) b z -
        derivative U ν n j b (restrict e z)) E :=
      ⟨(hT n (e ∘ j) b).sub
        ((preserving_restrict ν e).integrable_comp_of_integrable (hU n j b)),
        h.retained j hh.1 hh.2 b⟩
    exact hm.mul (weight_bound n p hL (fun t => hpos (e (j t))) b)
  simp only [omittedTuple, ite_eq_right hh, ite_eq_right (mt (old_far hy j).mp hh), sub_zero]
  exact MeanAbs.zero (by have := zero_le_one.trans hL; positivity)

theorem LongChange.bound (h : LongChange T U e ν M n E)
    (hT : IntegrableTable ν T) (hU : IntegrableTable ν U) (hy : ∀ j, U.pos j = T.pos (e j))
    (p : Part) (hL : 1 ≤ L) (hpos : ∀ i, ‖T.pos i‖ ≤ L) (hE : 0 ≤ E) :
    let J := affineJet (polarization p)
    let A := affineFlux (polarization p)
    MeanAbs μ (fun z => omitted T ν (observed T z) M J A n -
      omitted U ν (observed U (restrict e z)) M J A n) (4096 * L ^ 3 * (tupleCount I n * E)) := by
  have hj : Function.Injective (fun j : Fin n → K => e ∘ j) :=
    fun _ _ he => funext fun t => e.injective (congrFun he t)
  have hs := MeanAbs.change_sum hj (omittedTuple T ν M p n)
    (fun z => omittedTuple U ν M p n (restrict e z)) (h.added_omit hT p hL hpos hE)
    (h.retained_omit hT hU hy p hL hpos hE)
  have he : Fintype.card Label = 6 := by simp [Label]
  dsimp only
  simp_rw [omitted_eq, ← mul_sub]
  have hm := hs.mul (le_of_eq (abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹)))
  convert hm using 1
  simp only [tupleCount, Fintype.card_fun, Fintype.card_fin, he, Nat.cast_pow, Nat.cast_ofNat]
  ring

theorem defect_change (hT : IntegrableTable ν T) (hU : IntegrableTable ν U)
    (hy : ∀ j, U.pos j = T.pos (e j)) (p : Part)
    (hL : 1 ≤ L) (hpos : ∀ i, ‖T.pos i‖ ≤ L) (hE : 0 ≤ E)
    (h₂ : LongChange T U e ν M 2 E) (h₃ : LongChange T U e ν M 3 E) :
    let J := affineJet (polarization p)
    let A := affineFlux (polarization p)
    MeanAbs μ (fun z => defect T ν (observed T z) M J A -
      defect U ν (observed U (restrict e z)) M J A)
        (4096 * L ^ 3 * ((tupleCount I 2 + tupleCount I 3) * E)) := by
  dsimp only
  simp_rw [defect, add_sub_add_comm]
  rw [add_mul, mul_add]
  exact (h₂.bound hT hU hy p hL hpos hE).add (h₃.bound hT hU hy p hL hpos hE)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
