module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap.Periodic

/-! The grid estimate integrated over the discrete marked diagrams.
The only input concerning separated tuples is the physical square for
one fixed alternating sign sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap

open NonGaussian MeasureTheory StatisticalMechanics.Susceptibility.Average
open scoped Classical

structure Law (V : Type) where
  Outcome : Type
  [countable : Countable Outcome]
  [measurable : MeasurableSpace Outcome]
  [single : MeasurableSingletonClass Outcome]
  μ : Measure Outcome
  [probability : IsProbabilityMeasure μ]
  sample : Outcome → Pattern V

attribute [instance] Law.countable Law.measurable Law.single Law.probability

namespace Law

variable {V E : Type} (D : Law V) {m l p L : ℕ} {F : Finset Site} {o : Site}

def moment (π : Site → V) (F : Finset Site) (m : ℕ) :=
  ∫ ω, (D.sample ω).region π F ^ m ∂D.μ

theorem integrable_power (π : Site → V) (F : Finset Site) (m : ℕ) :
    Integrable (fun ω => (D.sample ω).region π F ^ m) D.μ := by
  refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
    ((F.card:ℝ)^m) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg ((D.sample ω).region_nonneg _ _) _)]
  exact pow_le_pow_left₀ ((D.sample ω).region_nonneg _ _) ((D.sample ω).region_le _ _) _

theorem trivial_bound (π : Site → V) (F : Finset Site) (m : ℕ) :
    D.moment π F m ≤ (F.card:ℝ)^m := by
  refine (integral_mono (D.integrable_power π F m) (integrable_const ((F.card:ℝ)^m))
    (fun ω => pow_le_pow_left₀ ((D.sample ω).region_nonneg _ _)
      ((D.sample ω).region_le _ _) _)).trans_eq ?_
  simp

theorem integrable_kept (π : Site → V) (l : ℕ) (t : Fin m → F) :
    Integrable (fun ω => (D.sample ω).kept π l t) D.μ := by
  refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
    1 (ae_of_all _ fun ω => ?_)
  rw [Pattern.kept]
  split
  · rw [Real.norm_of_nonneg ((D.sample ω).product_nonneg _)]
    exact (D.sample ω).product_le _
  norm_num

/-- Only distinct physical sites enter the comparison. -/
def dominates [Fintype V] [Fintype E] (R : Rotor V E) (m : ℕ) : Prop :=
  ∀ x : Fin m → V, Function.Injective x →
    (∫ ω, (D.sample ω).product x ∂D.μ) ≤ R.read (alternatingCharge x) ^ 2

theorem integrated_grid (π : Site → V) (hmp : m ≤ p) (he : CanExtract m p)
    (hl : 1 ≤ l) (hf : F ⊆ Encounter.cube o (3*(L*l))) (hm : 0 < m) :
    D.moment π F m ≤
      childPrice p * (∑ i : Fin 3 → Fin (3*L), D.moment π (NearLeg.window F o l i) m) +
      tuplePrice m p * ∑ t : Fin m → F, ∫ ω, (D.sample ω).kept π l t ∂D.μ := by
  let T (ω : D.Outcome) (i : Fin 3 → Fin (3*L)) :=
    (D.sample ω).region π (NearLeg.window F o l i) ^ m
  let S (ω : D.Outcome) (t : Fin m → F) := (D.sample ω).kept π l t
  have ht (i) (_ : i ∈ Finset.univ) : Integrable (fun ω => T ω i) D.μ :=
    D.integrable_power _ _ _
  have hs (t) (_ : t ∈ Finset.univ) : Integrable (fun ω => S ω t) D.μ :=
    D.integrable_kept _ _ _
  have h₁ := (integrable_finsetSum _ ht).const_mul (childPrice p)
  have h₂ := (integrable_finsetSum _ hs).const_mul (tuplePrice m p)
  have h := integral_mono (D.integrable_power π F m) (h₁.add h₂)
    (fun ω => (D.sample ω).grid_le π hmp he hl hf hm)
  simp only [Pi.add_apply] at h
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,integral_finsetSum _ ht,
    integral_finsetSum _ hs] at h
  exact h

theorem grid_bound [Fintype V] [Fintype E] {R : Rotor V E} {K : ℝ}
    (π : Site → V) (hπ : Set.InjOn π F) (hmp : m ≤ p) (he : CanExtract m p)
    (hl : 1 ≤ l) (hf : F ⊆ Encounter.cube o (3*(L*l))) (hm : 0 < m)
    (hD : D.dominates R m) (hK : 0 ≤ K)
    (hk : ∀ t : Fin m → F, NearLeg.separated l t →
      R.read (alternatingCharge (fun i => π (t i).val)) ^ 2 ≤ K) :
    D.moment π F m ≤
      childPrice p * (∑ i : Fin 3 → Fin (3*L), D.moment π (NearLeg.window F o l i) m) +
      tuplePrice m p * ((F.card:ℝ)^m * K) := by
  refine (D.integrated_grid π hmp he hl hf hm).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (by unfold tuplePrice; positivity)))
  refine (Finset.sum_le_card_nsmul _ _ K (fun t _ => ?_)).trans_eq ?_
  · by_cases hs : NearLeg.separated l t
    · simp only [Pattern.kept,hs,ite_true]
      refine (hD _ ?_).trans (hk t hs)
      intro i j hx
      have hx' := hπ (t i).property (t j).property hx
      by_contra hij
      have hd : (l:ℝ) ≤ dist (t i).val (t j).val := hs hij
      rw [hx',dist_self] at hd
      exact (Nat.cast_pos.mpr hl : 0 < (l:ℝ)).not_ge hd
    simpa [Pattern.kept,hs] using hK
  rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Nat.cast_pow]

theorem second (π : Site → V) (F : Finset Site) (hm : 2 ≤ m)
    {C Y : ℝ} (hY : 0 < Y) (hC : D.moment π F m ≤ C * Y^m) :
    D.moment π F 2 ≤ (1+C) * Y^2 := by
  have ht (x : ℝ) (hx : 0 ≤ x) : x^2 ≤ Y^2 + x^m / Y^(m-2) := by
    rcases le_total x Y with h|h
    · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ hx h _) (by positivity)
    refine le_add_of_nonneg_of_le (sq_nonneg _) ((le_div_iff₀ (by positivity)).mpr ?_)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY.le h (m-2))
      (sq_nonneg x)).trans_eq (by rw [← pow_add,Nat.add_sub_of_le hm])
  have hi := D.integrable_power π F m
  have hi' := hi.div_const (Y^(m-2))
  have h := integral_mono (D.integrable_power π F 2)
    ((integrable_const (Y^2)).add hi') (fun ω => ht _ ((D.sample ω).region_nonneg _ _))
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) hi',integral_div] at h
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at h
  refine h.trans ((add_le_add le_rfl (div_le_div_of_nonneg_right hC (by positivity))).trans_eq ?_)
  rw [add_mul,one_mul,add_right_inj,div_eq_iff (by positivity),mul_assoc,← pow_add,
    Nat.add_sub_of_le hm]

end Law
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap
end
