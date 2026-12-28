module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Long

/-! Under the common noise coupling only the short tuples require a
comparison of the two posterior laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open scoped Classical

namespace Trim

variable {I J : Type} [Fintype I] [Fintype J] {T : Grid.Table I} {U : Grid.Table J}
    {e : J ↪ I} {L E : ℝ} {ν : Grid.Law} {n : ℕ}

/-- Before summing, only the short tuples which start at this root
enter the estimate. -/
def ShortBound (T : Grid.Table I) (U : Grid.Table J) (e : J ↪ I) (ν : Grid.Law)
    (L : ℝ) (n : ℕ) (E : ℝ) : Prop :=
  ∀ i : Fin n → J, Grid.Included U L n i → ∀ b,
    (∫ x, |derivative T ν n (e ∘ i) b x - derivative U ν n i b (restrict e x)|
      ∂ν.toMeasure.prod (Grid.noise I)) ≤ E

private theorem count_sum {α Ω : Type} [Fintype α] [MeasurableSpace Ω] {Q : Measure Ω}
    {f : α → Ω → ℝ} (h : ∀ i, Integrable (f i) Q ∧ (∫ x, f i x ∂Q) ≤ E) :
    Integrable (fun x => ∑ i, f i x) Q ∧
      (∫ x, ∑ i, f i x ∂Q) ≤ Fintype.card α * E := by
  refine ⟨integrable_finsetSum _ fun i _ => (h i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (h i).1]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).2).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem ShortBound.integral (h : ShortBound T U e ν L n E)
    (hT : IntegrableTable ν T) (hU : IntegrableTable ν U) (hE : 0 ≤ E) :
    let F := fun x => shortCost T U e ν (observed T x) (observed U (restrict e x)) L n
    Integrable F (ν.toMeasure.prod (Grid.noise I)) ∧
      (∫ x, F x ∂ν.toMeasure.prod (Grid.noise I)) ≤ Chain.tupleCount J n * E := by
  let Q := ν.toMeasure.prod (Grid.noise I)
  let f (i : Fin n → J) (b : Fin n → Posterior.Axis) (x : Sample I) :=
    |derivative T ν n (e ∘ i) b x - derivative U ν n i b (restrict e x)|
  let g (i : Fin n → J) (x : Sample I) :=
    if Grid.Included U L n i then ∑ b, f i b x else 0
  have hg (i : Fin n → J) : Integrable (g i) Q ∧ (∫ x, g i x ∂Q) ≤ 6 ^ n * E := by
    by_cases hi : Grid.Included U L n i
    · have hb (b) : Integrable (f i b) Q ∧ (∫ x, f i b x ∂Q) ≤ E :=
        ⟨((hT n (e ∘ i) b).sub
          ((preserving_restrict ν e).integrable_comp_of_integrable (hU n i b))).abs,h i hi b⟩
      have he : Fintype.card Posterior.Axis = 6 := by simp [Posterior.Axis]
      simpa only [g,ite_eq_left hi,Fintype.card_fun,Fintype.card_fin,he,Nat.cast_pow,
        Nat.cast_ofNat] using count_sum hb
    · simp only [g,ite_eq_right hi,integral_zero]
      exact ⟨integrable_const _,by positivity⟩
  obtain ⟨hi,hb⟩ := count_sum hg
  dsimp only
  refine ⟨hi.const_mul _,?_⟩
  rw [show (fun x => shortCost T U e ν (observed T x) (observed U (restrict e x)) L n) =
    (fun x => (n.factorial : ℝ)⁻¹ * ∑ i, g i x) from rfl,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹)).trans_eq ?_
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Chain.tupleCount,mul_assoc]

theorem short_root (h : Trim T U e L) (p : Part) (hT : IntegrableTable ν T)
    (hU : IntegrableTable ν U) (hc : T.pos T.root = 0) (hL : 1 ≤ L) (hE : 0 ≤ E)
    (h₂ : ShortBound T U e ν L 2 E) (h₃ : ShortBound T U e ν L 3 E) :
    (∫ σ, |Grid.root ν L p T σ - Grid.root ν L p U σ| ∂ν.toMeasure) ≤
      4096 * L ^ 3 * ((Chain.tupleCount J 2 + Chain.tupleCount J 3) * E) := by
  obtain ⟨hi,hi'⟩ := h₂.integral hT hU hE
  obtain ⟨hj,hj'⟩ := h₃.integral hT hU hE
  have hp : 0 ≤ L := zero_le_one.trans hL
  have hd := ((hT.strain L p).sub
    ((preserving_restrict ν e).integrable_comp_of_integrable (hU.strain L p))).abs
  refine (root_dist e hT hU L L p).trans ?_
  refine (integral_mono hd ((hi.add hj).const_mul (4096 * L ^ 3)) ?_).trans ?_
  · intro x
    simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply,Grid.strain]
    rw [add_sub_add_comm,mul_add]
    exact (abs_add_le _ _).trans
      (add_le_add (h.short_le ν p hc hL _ _ 2) (h.short_le ν p hc hL _ _ 3))
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add hi hj,add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hi' hj') (by positivity)

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
