module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cluster.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field.Sample

/-! An explicit dimension bound for the sampled report scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory

namespace Cluster

open Mesh.Grid

variable {E H : Type} [MeasurableSpace E] [MeasurableSpace H]
    {P : Measure E} {Q : Measure H} {F G : E → ℝ} {A B c : ℝ}

theorem Square.comap (hf : Square P F A) {g : H → E} (hg : MeasurePreserving g Q P) :
    Square Q (fun x => F (g x)) A := by
  refine ⟨hf.measurable.comp hg.measurable, hg.integrable_comp_of_integrable hf.integrable, ?_⟩
  have he := integral_map hg.aemeasurable (f := fun x => F x ^ 2)
    ((hf.measurable.pow_const 2).aestronglyMeasurable)
  rw [hg.map_eq] at he
  exact he.symm.trans_le hf.le

theorem Square.max_pair (hf : Square P F A) (hg : Square P G B) :
    Square P (fun x => max (F x) (G x)) (A + B) := by
  have hm := hf.measurable.max hg.measurable
  have hp (x) : max (F x) (G x) ^ 2 ≤ F x ^ 2 + G x ^ 2 := by
    rcases le_total (F x) (G x) with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (sq_nonneg _)
    rw [max_eq_left h]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hi := (hf.integrable.add hg.integrable).mono_nonneg (hm.pow_const 2).aestronglyMeasurable
    (.of_forall fun _ => sq_nonneg _) (.of_forall hp)
  refine ⟨hm, hi, (integral_mono hi (hf.integrable.add hg.integrable) hp).trans ?_⟩
  rw [integral_add' hf.integrable hg.integrable]
  exact add_le_add hf.le hg.le

def scaleCost (c B : ℝ) : ℝ := 5 ^ 6 * (1 + momentCost c B 12 + noiseMoment)

theorem scaleCost_pos (hc : 0 < c) (hB : 1 ≤ B) : 0 < scaleCost c B := by
  have hm := momentCost_pos hc hB 12
  have hn := noiseMoment_nonneg
  unfold scaleCost
  positivity

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {ν : ProbabilityMeasure Ω} {S : I × Fin 2 → Ω → ℝ}

private theorem twelfth_bound (hc : 0 < c) (hB : 1 ≤ B) (hS : ∀ u, Controlled ν c B (S u)) :
    Integrable (fun ω => twelfth (table S ω)) ν.toMeasure ∧
      (∫ ω, twelfth (table S ω) ∂ν.toMeasure) ≤
        Fintype.card (I × Fin 2) * momentCost c B 12 := by
  have hx (u : I × Fin 2) : Integrable (fun ω => S u ω ^ 12) ν.toMeasure ∧
      (∫ ω, S u ω ^ 12 ∂ν.toMeasure) ≤ momentCost c B 12 := by
    simpa only [Even.pow_abs (show Even 12 by decide)] using (hS u).abs_moment hc hB 12
  refine ⟨integrable_finsetSum _ (fun u _ => (hx u).1), ?_⟩
  unfold twelfth table
  rw [integral_finsetSum _ (fun u _ => (hx u).1)]
  refine (Finset.sum_le_sum (s := Finset.univ) fun u _ => (hx u).2).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem measurable_size {J : Type} [Fintype J] : Measurable (size (I := J)) :=
  (measurable_const.add (Finset.measurable_fun_sum _ fun u _ =>
    (measurable_pi_apply u).pow_const 2)).add measurable_const

private theorem scale_bound (I : Type) [Fintype I] (hc : 0 < c) (hB : 1 ≤ B) :
    (5 * dimension I) ^ 6 * (1 + Fintype.card (I × Fin 2) * momentCost c B 12 +
      Fintype.card (I × Fin 2) * noiseMoment) ≤ scaleCost c B * dimension I ^ 8 := by
  have hm := momentCost_pos hc hB 12
  have hn := noiseMoment_nonneg
  have h₁ := one_le_dimension I
  have hd := dimension_pos I
  have h₂ : dimension I ≤ dimension I ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left hd.le h₁
  have h₃ : (Fintype.card (I × Fin 2) : ℝ) ≤ dimension I ^ 2 :=
    (le_add_of_nonneg_left zero_le_one).trans h₂
  have he := add_le_add (add_le_add (h₁.trans h₂) (mul_le_mul_of_nonneg_right h₃ hm.le))
    (mul_le_mul_of_nonneg_right h₃ hn)
  refine (mul_le_mul_of_nonneg_left he (show 0 ≤ (5 * dimension I) ^ 6 by positivity)).trans_eq ?_
  unfold scaleCost
  ring

theorem scale_square (hc : 0 < c) (hB : 1 ≤ B) (hS : ∀ u, Controlled ν c B (S u)) :
    Square (ν.toMeasure.prod (noise I)) (fun p => size (output S p) ^ 3)
      (scaleCost c B * dimension I ^ 8) := by
  have hm := (measurable_size.comp (measurable_output fun u => (hS u).measurable)).pow_const 3
  obtain ⟨hs, hs'⟩ := twelfth_bound hc hB hS
  obtain ⟨hn, hn'⟩ := noise_integral I
  have hi := ((integrable_const (1 : ℝ)).add (hs.comp_fst (noise I))).add (hn.comp_snd ν.toMeasure)
  have hp (p : Ω × (I × Fin 2 → ℝ)) : (size (output S p) ^ 3) ^ 2 ≤
      (5 * dimension I) ^ 6 * (1 + twelfth (table S p.1) + twelfth p.2) := by
    rw [← pow_mul]
    cases isEmpty_or_nonempty I
    · norm_num [size, dimension, twelfth]
    · exact size_six (table S p.1) p.2
  have hu := hi.const_mul ((5 * dimension I) ^ 6)
  have ht := hu.mono_nonneg (hm.pow_const 2).aestronglyMeasurable
    (.of_forall fun _ => sq_nonneg _) (.of_forall hp)
  refine ⟨hm, ht, (integral_mono ht hu hp).trans (le_trans ?_ (scale_bound I hc hB))⟩
  rw [integral_const_mul, integral_add' ((integrable_const (1 : ℝ)).add
    (hs.comp_fst (noise I))) (hn.comp_snd ν.toMeasure),
    integral_add' (integrable_const (1 : ℝ)) (hs.comp_fst (noise I)),
    integral_const, integral_fun_fst (fun ω => twelfth (table S ω)), integral_fun_snd twelfth]
  simp only [probReal_univ, one_smul, hn']
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hs') le_rfl) (by positivity)

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
