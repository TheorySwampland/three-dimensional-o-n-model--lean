module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour.Magnetic

/-! The fourth moment of four disjoint ordinary windows. The two pairings
across the plane give equal contributions for radial windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open Chain (Paint paint pullings)
open scoped ComplexConjugate
open scoped Classical ENNReal Topology


variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {D : ℕ} {u : ℝ} {f f' k k' : Space → ℝ} (E : Frame N)

/-- Two pairs with equal contractions across the plane. -/
structure Paired (D : ℕ) (f f' k k' : Space → ℝ) (u : ℝ) : Prop where
  first : Window D f
  second : Window D f'
  third : Window D k
  fourth : Window D k'
  left : Disjoint (tsupport f) (tsupport f')
  right : Disjoint (tsupport k) (tsupport k')
  disjoint : Disjoint (tsupport f) (tsupport k)
  disjoint' : Disjoint (tsupport f) (tsupport k')
  disjoint₂ : Disjoint (tsupport f') (tsupport k)
  disjoint₂' : Disjoint (tsupport f') (tsupport k')
  value : Hit.pair k f = u
  value' : Hit.pair k' f = u
  value₂ : Hit.pair k f' = u
  value₂' : Hit.pair k' f' = u

theorem ordinary_clean (hf : Window D f) (hk : Window D k)
    (hd : Disjoint (tsupport f) (tsupport k)) (a b : ZMod 3) :
    Chain.Clean (4 * D + 1) [ordinary E a f, ordinary E b k] := by
  simp only [Chain.Clean, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, List.pairwise_cons, List.Pairwise.nil]
  exact ⟨⟨⟨trivial, hf.cont, hf.compact, hf.inside⟩,
    trivial, hk.cont, hk.compact, hk.inside⟩, hd⟩

theorem paired_clean (hp : Paired D f f' k k' u) (a b : ZMod 3) :
    Chain.Clean (4 * D + 1) [ordinary E a f, ordinary E a f', ordinary E b k, ordinary E b k'] := by
  simp only [Chain.Clean, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, List.pairwise_cons, List.Pairwise.nil]
  exact ⟨⟨⟨trivial, hp.first.cont, hp.first.compact, hp.first.inside⟩,
    ⟨trivial, hp.second.cont, hp.second.compact, hp.second.inside⟩,
    ⟨trivial, hp.third.cont, hp.third.compact, hp.third.inside⟩,
    trivial, hp.fourth.cont, hp.fourth.compact, hp.fourth.inside⟩,
    ⟨hp.left, hp.disjoint, hp.disjoint'⟩, ⟨hp.disjoint₂, hp.disjoint₂'⟩, hp.right⟩

theorem paint_empty (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L R : ℕ) :
    paint i j ν L R [] = 1 := by simp [paint]

theorem ordinary_limit (hC : Chain.Colour i j ν) (hf : Window D f) (hk : Window D k)
    (hd : Disjoint (tsupport f) (tsupport k)) (a b : ZMod 3) :
    Tendsto (fun R => paint i j ν (4 * D + 1) R [ordinary E a f, ordinary E b k]) atTop
      (𝓝 ((if a = b then 1 else 0 : ℂ) * Hit.pair k f)) := by
  have h1 := hC _ _ _ _ (ordinary_clean E hf hk hd a b)
  simp only [ordinary, pullings, Paint.contract, single_one_dotProduct, Pi.single_apply,
    E.injective.eq_iff, List.map_nil, List.map_cons, List.nil_append, List.sum_cons, List.sum_nil,
    add_zero, paint_empty, mul_one] at h1
  simpa only [sub_add_cancel, zero_add, Hit.pair, ordinary] using
    h1.add (tendsto_const_nhds (x := (if a = b then 1 else 0 : ℂ) * Hit.pair k f))

theorem wick (hC : Chain.Colour i j ν) (hp : Paired D f f' k k' u) (a b : ZMod 3) :
    Tendsto (fun R => ∫ s, duo E i j ν D R a f f' s * duo E i j ν D R b k k' s ∂ν.toMeasure)
      atTop (𝓝 ((Hit.pair f' f : ℂ) * Hit.pair k' k + if a = b then 2 * (u : ℂ) ^ 2 else 0)) := by
  have h1 := hC _ _ _ _ (paired_clean E hp a b)
  have h2 := (ordinary_limit E hC hp.third hp.fourth hp.right b b).const_mul (Hit.pair f' f : ℂ)
  let δ : ℂ := if a = b then 1 else 0
  have h3 := (ordinary_limit E hC hp.second hp.fourth hp.disjoint₂' a b).const_mul
    (δ * Hit.pair k f)
  have h4 := (ordinary_limit E hC hp.second hp.third hp.disjoint₂ a b).const_mul
    (δ * Hit.pair k' f)
  have pair_eq (w z : Space → ℝ) : (∫ x, w x * Chain.newton z x) = Hit.pair w z := rfl
  have h5 := h1.add (h2.add (h3.add h4))
  simp only [ordinary, pullings, Paint.contract, single_one_dotProduct, Pi.single_apply,
    E.injective.eq_iff, List.map_nil, List.map_cons, List.nil_append, List.sum_cons, List.sum_nil,
    add_zero, ite_true, one_mul, δ, pair_eq, zero_add, sub_add_cancel] at h5
  rw [hp.value, hp.value', hp.value₂, hp.value₂'] at h5
  have he : (if a = b then (1 : ℂ) else 0) * u * ((if a = b then 1 else 0) * u) +
      (if a = b then (1 : ℂ) else 0) * u * ((if a = b then 1 else 0) * u) =
      if a = b then 2 * (u : ℂ) ^ 2 else 0 := by split_ifs <;> ring
  rw [he] at h5
  simpa only [paint, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one,
    ordinary, duo, mul_assoc] using h5

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour
end
