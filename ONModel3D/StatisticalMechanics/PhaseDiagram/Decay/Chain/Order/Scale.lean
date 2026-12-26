module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Order.Lower

/-! Apply the optional-subset estimate with a common scale to every tensor
order. Even rows use the ordinary denominator. Odd rows include one auxiliary site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {k o : Fin n} {D : Finset (Fin n)} {p : Fin n → Space}
  {f : Fin n → Fin N → ℝ} {g : Fin N → ℝ}

theorem Context.even_scale (H : Context i j β ν) (hn : 2 ≤ n) (he : Even n)
    (hp : Function.Injective p) (hf : Admissible i f D) (hk : k ∉ D) (hD : Even D.card) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : Fin n → Space) (a : Fin 3), Fixed k p q →
      (∀ l m, l ≠ m → q l a ≠ q m a) → ∀ᶠ R in atTop,
        atPoints i j ν R f q Finset.univ D ≤ C * sourceSum q k := by
  obtain ⟨m,hm,hjm⟩ := H.third
  obtain ⟨v,_,hv,_,_,hpos⟩ := Duration.fixed_directions H.ne hm hjm n
  have hv' (l) := (hv l).le
  obtain ⟨B,hB,h1⟩ := compare_direction H.state H.ne hv' hpos
  obtain ⟨C,hC,h2⟩ := H.low_bound hn hp
  obtain ⟨c,hc,h3⟩ := H.low_floor hn he hp hv' hpos k
  refine ⟨B * allowance c C n,mul_pos hB (allowance_pos _ hC _),fun q a hq ha => ?_⟩
  filter_upwards [h2 k q a hq ha v,h3 q a hq ha] with R h4 h5
  rw [mul_assoc]
  refine (h1 R (corners R q) f D hf).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
  have h6 := H.optional_bound (D := D) hv' (corners R q) he hD hc hC (sourceSum_pos hn ha k)
    h5 (h4 _ _ ⟨hv',by simp⟩ (Finset.empty_subset _) (by simp) (by simp))
    (w := fun _ => 1) (fun _ => zero_le_one) (fun S hS => by
      rw [Finset.prod_const_one,one_mul]
      refine h4 _ _ ⟨hv',fun l _ => hv l⟩ (Finset.subset_univ _)
        (Finset.mem_powersetCard.mp hS).2.le (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩)
      exact fun h => hk ((Finset.mem_powersetCard.mp hS).1 h))
  simpa only [Finset.prod_const_one,one_mul] using h6

theorem Context.aux_scale (H : Context i j β ν) (hn : 2 ≤ n) (he : Even n)
    (hp : Function.Injective p) (hko : k ≠ o) (ho : o ∉ D) (hk : k ∉ D) (hD : Odd D.card)
    (h0 : f o = 0) (hf : ∀ l, l ≠ o → ∑ a ∈ Finset.univ.erase i, f l a ^ 2 = 1)
    (hpos : ∀ l m, l ≠ m → 0 < skew i (f l) (f m))
    (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1) (hcf : ∀ l, 1 ≤ skew i g (f l)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : Fin n → Space) (a : Fin 3), Fixed k p q →
      (∀ l m, l ≠ m → q l a ≠ q m a) → ∀ᶠ R in atTop,
        atPoints i j ν R f q (Circle.others o) D ≤ C * sourceSum q k := by
  have hf' (l) : ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1 := by
    by_cases hl : l = o
    · simp [hl,h0]
    · exact (hf l hl).le
  obtain ⟨C,hC,h2⟩ := H.low_bound hn hp
  obtain ⟨c,hc,h3⟩ := H.low_floor hn he hp hf' hpos k
  have hN : (0:ℝ) < N := by exact_mod_cast N.pos
  refine ⟨N * allowance c (2*C) n,mul_pos hN (allowance_pos _ (by positivity) _),
    fun q a hq ha => ?_⟩
  filter_upwards [h2 k q a hq ha f,h2 k q a hq ha (Function.update f o g),h3 q a hq ha,
    (Circle.tendsto_double H.state H.ne).eventually_le_const one_pos] with R h4 h5 h6 h7
  rw [mul_assoc]
  refine H.auxiliary_bound hko h0 hf hg hcf (corners R q) he ho hk hD h7 hc hC
    (sourceSum_pos hn ha k) h6 (fun v hv => ?_)
  rcases hv with rfl | rfl
  · exact h4
  · exact h5


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
