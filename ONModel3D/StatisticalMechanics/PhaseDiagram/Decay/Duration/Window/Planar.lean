module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Pack
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Fact

/-! The uniform bound for colour words with at most two doubled labels off the diagonals.
The expansion into signs is performed before using the planar bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter MeasureTheory
open Selector
open Selector.Circle
open scoped Classical Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Finset
open QuantumFieldTheory.SpinField.Critical.Charge (coord)

variable {n : ℕ} {s D : Finset (Fin n)}

/-- The signed planar atom at a mark. -/
def signedAtom (c : Fin n → Bool) (x : Fin n → Site) (D : Finset (Fin n))
    (l : Fin n) : Chain.Atom :=
  if l ∈ D then .pole (c l) (x l) else .wave (c l) (Finsupp.single (x l) 1)

theorem look_direction (hij : i ≠ j) (b : Bool) (y : Site) (σ : SpinConfiguration N) :
    look (null i (direction j b)) y σ = Chain.signed b (coord i j (σ y)) := by
  cases b
  · exact (look_coord hij y σ).2
  · exact (look_coord hij y σ).1

theorem signed_value (hij : i ≠ j) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (c : Fin n → Bool) (x : Fin n → Site) (hD : D ⊆ s) (σ : SpinConfiguration N) :
    Chain.value i j ν R (s.toList.map (signedAtom c x D)) σ =
      ((∏ l ∈ s, look (null i (direction j (c l))) (x l) σ) *
        ∏ l ∈ D, look (null i (direction j (c l))) (x l) σ) /
        ((√(axial i j ν R) : ℂ) ^ (s \ D).card * (double i j ν R : ℂ) ^ D.card) := by
  let a (l : Fin n) := look (null i (direction j (c l))) (x l) σ
  have h1 (l) (hl : l ∈ s \ D) : (signedAtom c x D l).value i j ν R σ =
      a l / (√(axial i j ν R) : ℂ) := by
    simp [signedAtom, (mem_sdiff.mp hl).2, Chain.Atom.value, a, look_direction hij]
  have h2 (l) (hl : l ∈ D) : (signedAtom c x D l).value i j ν R σ =
      a l * a l / (double i j ν R : ℂ) := by
    simp only [signedAtom, hl, ite_true, Chain.Atom.value, a, look_direction hij]
    cases c l <;> simp [Chain.signed, sq]
  rw [Chain.value, List.map_map, prod_map_toList, ← prod_sdiff hD]
  simp only [Function.comp_apply]
  rw [prod_congr rfl h1, prod_congr rfl h2, prod_div_distrib, prod_div_distrib, prod_const,
    prod_const, prod_mul_distrib, div_mul_div_comm, ← mul_assoc, prod_sdiff hD]

theorem planar_eq (hij : i ≠ j) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (c : Fin n → Bool) (x : Fin n → Site) (hD : D ⊆ s) :
    Circle.word i j ν R (direction j ∘ c) x s D =
      (√2) ^ (s \ D).card * Chain.mean i j ν R (s.toList.map (signedAtom c x D)) := by
  have h1 : (∫ σ, Chain.value i j ν R (s.toList.map (signedAtom c x D)) σ ∂ν.toMeasure) =
      Circle.read ν (fun k => null i ((direction j ∘ c) k)) x s D /
        (((√(axial i j ν R)) ^ (s \ D).card * double i j ν R ^ D.card : ℝ) : ℂ) := by
    rw [Circle.read, ← integral_div]
    push_cast
    exact integral_congr_ae (.of_forall (signed_value hij ν R c x hD))
  rw [Chain.mean, h1, Complex.div_ofReal_re, Circle.word, div_pow]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem signed_spread {x : Fin n → Site} {R : ℕ} {δ L : ℝ}
    (hx : ∀ l ∈ s, ‖x l‖ ≤ L * R) (hsep : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → δ * R ≤ dist (x k) (x l))
    (c : Fin n → Bool) (D : Finset (Fin n)) :
    Chain.Spread δ L 1 R (s.toList.map (signedAtom c x D)) := by
  have hr (l) : (signedAtom c x D l).region = {x l} := by
    unfold signedAtom
    split_ifs <;> simp [Chain.Atom.region]
  constructor
  · intro e he
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
    refine ⟨?_, fun y hy => ?_⟩
    · unfold signedAtom
      split_ifs <;> simp [Chain.Atom.weight]
    · rw [hr, mem_singleton] at hy
      exact hy ▸ hx l (mem_toList.mp hl)
  · refine List.pairwise_map.mpr (s.nodup_toList.pairwise_of_forall_ne fun k hk l hl hkl => ?_)
    intro y hy z hz
    rw [hr, mem_singleton] at hy hz
    rw [hy, hz]
    exact hsep k (mem_toList.mp hk) l (mem_toList.mp hl) hkl

/-- A uniform bound whenever the matchings admit a choice of signs. -/
theorem word_bound_of_sign (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hb : Chain.Bounded i j ν) (n : ℕ) (δ L : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ (f : Fin n → Fin N → ℝ) (x : Fin n → Site)
      (s D : Finset (Fin n)), (∀ l, ∑ a ∈ univ.erase i, f l a ^ 2 ≤ 1) →
      CanSign (fun k l => skew i (f k) (f l)) s D → D ⊆ s →
      (∀ l ∈ s, ‖x l‖ ≤ L * R) → (∀ k ∈ s, ∀ l ∈ s, k ≠ l → δ * R ≤ dist (x k) (x l)) →
        Circle.word i j ν R f x s D ≤ C := by
  obtain ⟨M, R₀, hm⟩ := hb n δ L 1 hδ
  have hM : 0 < max M 1 := lt_max_of_lt_right one_pos
  have hc : 0 < Fintype.card (Fin n → Bool) := Fintype.card_pos
  refine ⟨Fintype.card (Fin n → Bool) * ((√2) ^ n * max M 1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop R₀] with R hR f x s D hf hs hD hx hsep
  refine (word_le_planar h hij hf hs R ((Growth.profile h hij).double_pos R).le x).trans ?_
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun c _ => ?_
  rw [planar_eq hij ν R c x hD]
  have hl : (s.toList.map (signedAtom c x D)).length ≤ n := by
    rw [List.length_map, length_toList]
    exact s.card_le_univ.trans_eq (Fintype.card_fin n)
  have he := (le_abs_self _).trans ((hm R hR _ hl (signed_spread hx hsep c D)).trans (le_max_left M 1))
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Real.one_le_sqrt.mpr one_le_two)
    ((s \ D).card_le_univ.trans_eq (Fintype.card_fin n))) hM.le

/-- Uniform bound at separated sites, for words with at most two double labels. -/
theorem word_bound (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hb : Chain.Bounded i j ν) (n : ℕ) (δ L : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ (f : Fin n → Fin N → ℝ) (x : Fin n → Site)
      (s D : Finset (Fin n)), (∀ l, ∑ a ∈ univ.erase i, f l a ^ 2 ≤ 1) →
      (∀ l ∈ D, ∑ a ∈ univ.erase i, f l a ^ 2 = 1) → D ⊆ s → D.card ≤ 2 →
      (∀ l ∈ s, ‖x l‖ ≤ L * R) → (∀ k ∈ s, ∀ l ∈ s, k ≠ l → δ * R ≤ dist (x k) (x l)) →
        Circle.word i j ν R f x s D ≤ C := by
  obtain ⟨C, hc, hC⟩ := word_bound_of_sign h hij hb n δ L hδ
  exact ⟨C, hc, hC.mono fun _ hR f x s D hf hu hD hd => hR f x s D hf (canSign_two hu hd) hD⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
