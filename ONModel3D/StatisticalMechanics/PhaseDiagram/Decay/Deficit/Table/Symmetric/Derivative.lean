module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The derivative tables of `exp (-(A : z ^ r) / r!)` and their square norm,
non-gaussianity/slow/stitch.md (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric

open Finset

open Tensor Partition

variable {V : Type} {r l : ℕ}

/-- A partition into sets with `r` elements is an ordering of a tensor power. -/
theorem prod_layer (hr : 0 < r) (A : (Fin r → V) → ℝ)
    (π : Finpartition (univ : Finset (Fin l × Fin r))) (h : ∀ C ∈ π.parts, #C = r) :
    ∃ e : Equiv.Perm (Fin l × Fin r), ∀ z : Fin l × Fin r → V,
      ∏ C ∈ π.parts, layerAt r A z C = power A fun q => z (e q) := by
  have hl : #π.parts = l := by
    have := π.sum_card_parts
    rw [sum_congr rfl h, sum_const, smul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at this
    exact Nat.eq_of_mul_eq_mul_right hr this
  let g : Fin l ≃ π.parts := (π.parts.equivFinOfCardEq hl).symm
  let E : Fin l × Fin r → Fin l × Fin r := fun q =>
    (((g q.1).1.equivFinOfCardEq (h _ (g q.1).2)).symm q.2).1
  have hE : Function.Injective E := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ e
    have m := (((g i).1.equivFinOfCardEq (h _ (g i).2)).symm k).2
    have m' := (((g i').1.equivFinOfCardEq (h _ (g i').2)).symm k').2
    have e' : (((g i).1.equivFinOfCardEq (h _ (g i).2)).symm k).1 =
      (((g i').1.equivFinOfCardEq (h _ (g i').2)).symm k').1 := e
    obtain rfl : i = i' := g.injective (Subtype.ext
      (π.eq_of_mem_parts (g i).2 (g i').2 m (e' ▸ m')))
    rw [((g i).1.equivFinOfCardEq (h _ (g i).2)).symm.injective (Subtype.ext e')]
  refine ⟨Equiv.ofBijective E (Finite.injective_iff_bijective.1 hE), fun z => ?_⟩
  rw [← prod_coe_sort, ← g.prod_comp]
  refine prod_congr rfl fun i _ => ?_
  rw [layerAt, dite_eq_left (h _ (g i).2)]
  rfl

theorem expo_layer_permute {A : (Fin r → V) → ℝ} (hs : IsSymmetric A) (z : Fin l × Fin r → V)
    (τ : Equiv.Perm (Fin l × Fin r)) :
    expo (layer r A fun q => z (τ q)) univ = expo (layer r A z) univ := by
  have := expo_map τ.toEmbedding (layer r A z) univ
  rw [map_univ_equiv] at this
  rw [this]
  congr 1
  ext C
  exact (layer_map hs τ.toEmbedding z C).symm

/-- The sum over partitions is the symmetrized tensor power times their number. -/
theorem expo_layer (hr : 0 < r) {A : (Fin r → V) → ℝ} (hs : IsSymmetric A)
    (z : Fin l × Fin r → V) :
    expo (layer r A z) univ = (l.uniformBell r : ℝ) * symmetrize (power (I := Fin l) A) z := by
  have pos : (0:ℝ) < ((Fintype.card (Fin l × Fin r)).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  have part (π : Finpartition (univ : Finset (Fin l × Fin r))) :
      ∑ τ : Equiv.Perm (Fin l × Fin r), ∏ C ∈ π.parts, layerAt r A (fun q => z (τ q)) C =
        (∏ C ∈ π.parts, if #C = r then (1:ℝ) else 0) *
          ∑ τ : Equiv.Perm (Fin l × Fin r), power A fun q => z (τ q) := by
    by_cases h : ∀ C ∈ π.parts, #C = r
    · obtain ⟨e, he⟩ := prod_layer hr A π h
      rw [prod_eq_one fun C hC => ite_eq_left (h C hC), one_mul]
      simp_rw [he]
      exact Equiv.sum_comp (Equiv.mulRight e) fun τ : Equiv.Perm (Fin l × Fin r) =>
        power A fun q => z (τ q)
    · push Not at h
      obtain ⟨C, hC, n⟩ := h
      rw [prod_eq_zero hC (ite_eq_right n), zero_mul]
      exact sum_eq_zero fun τ _ => prod_eq_zero hC (by rw [layerAt, dite_eq_right n])
  have total : ((Fintype.card (Fin l × Fin r)).factorial : ℝ) * expo (layer r A z) univ =
      (l.uniformBell r : ℝ) * ∑ τ : Equiv.Perm (Fin l × Fin r), power A fun q => z (τ q) := by
    rw [← expo_uniform hr l (univ : Finset (Fin l × Fin r)) (by simp), expo_uniform_sum, sum_mul,
      expo_layer_sum,
      ← sum_congr rfl fun π _ => part π, sum_comm, ← Fintype.card_perm, ← card_univ,
      ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun τ _ => (expo_layer_permute hs z τ).symm
  rw [symmetrize, mul_div_assoc', ← total, mul_div_cancel_left₀ _ pos.ne']

theorem removal_eq {ι : Type} [DecidableEq ι] (A : (Fin r → V) → ℝ) (x : ι → V) (B : Finset ι) :
    removal (layerAt r A x) B = expo (layer r (-A) x) B := by
  refine sum_congr rfl fun π _ => prod_congr rfl fun C _ => ?_
  by_cases h : #C = r
  · rw [layerAt, layer, layerAt, dite_eq_left h, dite_eq_left h]; rfl
  · rw [layerAt, layer, layerAt, dite_eq_right h, dite_eq_right h, neg_zero]

theorem symmetrize_power_neg (A : (Fin r → V) → ℝ) :
    symmetrize (power (I := Fin l) (-A)) =
      fun z => (-1) ^ l * symmetrize (power (I := Fin l) A) z := by
  ext z
  simp only [symmetrize, power, Pi.neg_apply, prod_neg, card_univ, Fintype.card_fin, ← mul_sum,
    mul_div_assoc]

/-- The derivative table of `exp (-(A : z ^ r) / r!)` in `l * r` slots. -/
theorem removal_layer {ι : Type} [DecidableEq ι] (hr : 0 < r) {A : (Fin r → V) → ℝ}
    (hs : IsSymmetric A) (e : Fin l × Fin r ↪ ι) (x : ι → V) :
    removal (layerAt r A x) (univ.map e) = (l.uniformBell r : ℝ) *
      ((-1) ^ l * symmetrize (power (I := Fin l) A) fun q => x (e q)) := by
  have hs' : IsSymmetric (-A) := fun π y => congrArg Neg.neg (hs π y)
  have p : pull e (layer r (-A) x) = layer r (-A) fun q => x (e q) := by
    ext C; exact layer_map hs' e x C
  rw [removal_eq, expo_map, p, expo_layer hr hs', symmetrize_power_neg]

/-- The derivative table vanishes if the number of slots is not a multiple of `r`. -/
theorem removal_layer_eq_zero {ι : Type} [DecidableEq ι] (A : (Fin r → V) → ℝ) (x : ι → V)
    {B : Finset ι} (h : ¬r ∣ #B) : removal (layerAt r A x) B = 0 := by
  refine sum_eq_zero fun π _ => ?_
  have : ∃ C ∈ π.parts, #C ≠ r := by
    by_contra n
    push Not at n
    refine h ⟨#π.parts, ?_⟩
    rw [← π.sum_card_parts, sum_congr rfl n, sum_const, smul_eq_mul, mul_comm]
  obtain ⟨C, hC, n⟩ := this
  exact prod_eq_zero hC (by rw [layerAt, dite_eq_right n, neg_zero])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric
end
