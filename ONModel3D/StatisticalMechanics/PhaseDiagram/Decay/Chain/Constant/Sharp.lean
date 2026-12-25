module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Ratio
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Leg

/-! The size of a word with the sharp exponent one for the double labels. An observable whose
labels sit at the scale `e` around one point has then a size which does not depend on
`e`, item 7 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Growth (envelope)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem sharp (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hn : Null i j ν) (hp : Positive i j ν) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Fin n → ℝ, (∀ k, 0 < t k) → ∀ᶠ R : ℕ in atTop, ∀ a : Fin n → Atom,
      (∀ k l, k ≠ l → ∀ x ∈ (a k).region, ∀ y ∈ (a l).region, t k * R ≤ dist x y) →
        |mean i j ν R (List.ofFn a)| ≤
          C * ∏ k, ((a k).weight * rate 1 (a k).isDouble (t k)) := by
  have p := Growth.profile h hij
  refine size_toll h hij hf (ρ' := 5/4) (by norm_num) ?_ n
  obtain ⟨K,hK,h1⟩ := double_ratio h hij hf hr hn hp
  obtain ⟨C,R₀,h2⟩ := hr (5/4) (by norm_num)
  refine ⟨max C 1 * K,by positivity,fun t ht => ?_⟩
  set s := min t 1
  have hs : 0 < s := by positivity
  have h3 : Tendsto (fun R : ℕ => s * (R:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hs
  filter_upwards [h1 s hs (min_le_right _ _),h3.eventually_ge_atTop (max R₀ 1 : ℕ)] with R h4 h5
  have h6 : max R₀ 1 ≤ ⌊s * R⌋₊ := Nat.le_floor h5
  have h7 : 1 ≤ ⌊s * R⌋₊ := (le_max_right _ _).trans h6
  have h8 : ⌊s * R⌋₊ ≤ ⌊t * R⌋₊ := Nat.floor_le_floor (by gcongr; exact min_le_left _ _)
  have h9 := (Growth.record_iff h7).mp (h2 _ ((le_max_left _ _).trans h6))
  rw [Real.rpow_neg_one]
  calc envelope i j ν (5/4) ⌊t * R⌋₊ ≤ envelope i j ν (5/4) ⌊s * R⌋₊ :=
        p.envelope_anti (by norm_num) h7 h8
    _ ≤ C * double i j ν ⌊s * R⌋₊ := h9
    _ ≤ max C 1 * (K * s⁻¹ * double i j ν R) := by
        refine mul_le_mul (le_max_left _ _) h4 (p.double_pos _).le (by positivity)
    _ = _ := by ring

/-- The labels of an observable at one point: their kinds, a bound for their weights and
their mutual distance. -/
structure Shape {n : ℕ} (κ : Fin n → Bool) (w : Fin n → ℝ) (τ : ℝ) (R : ℕ) (a : Fin n → Atom) :
    Prop where
  kind : ∀ k, (a k).isDouble = κ k
  weight : ∀ k, (a k).weight ≤ w k
  apart : ∀ k l, k ≠ l → ∀ x ∈ (a k).region, ∀ y ∈ (a l).region, τ * R ≤ dist x y

/-- The size of a shape. -/
def Shape.price {n : ℕ} (κ : Fin n → Bool) (w : Fin n → ℝ) (τ : ℝ) : ℝ := ∏ k, (w k * rate 1 (κ k) τ)

theorem Shape.price_nonneg {n : ℕ} {κ : Fin n → Bool} {w : Fin n → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hw : ∀ k, 0 ≤ w k) : 0 ≤ Shape.price κ w τ :=
  Finset.prod_nonneg fun k _ => mul_nonneg (hw k) (rate_pos _ _ hτ).le

/-- A shape in front of a word of separated labels. -/
theorem sharp_append (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hn : Null i j ν) (hp : Positive i j ν) (n m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (D : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (κ : Fin n → Bool) (w : Fin n → ℝ) (τ L : ℝ), 0 < τ →
      (∀ k, 0 ≤ w k) → ∀ᶠ R : ℕ in atTop, ∀ (a : Fin n → Atom) (V : List Atom), Shape κ w τ R a →
        V.length ≤ m → Spread δ L D R V → (∀ k, ∀ x ∈ (a k).region, ∀ b ∈ V, ∀ y ∈ b.region,
          τ * R ≤ dist x y ∧ δ * R ≤ dist x y) →
            |mean i j ν R (List.ofFn a ++ V)| ≤ C * Shape.price κ w τ := by
  choose K hK h1 using fun q : ℕ => sharp h hij hf hr hn hp (n + q)
  let b := max D 1 * max (rate 1 true δ) (rate 1 false δ)
  have hb1 (s : Bool) : rate 1 s δ ≤ max (rate 1 true δ) (rate 1 false δ) := by
    cases s
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hb : 0 < b := mul_pos (by positivity) ((rate_pos 1 true hδ).trans_le (hb1 true))
  have hS : 0 < ∑ q ∈ Finset.range (m+1), K q * b ^ q :=
    Finset.sum_pos (fun q _ => mul_pos (hK q) (pow_pos hb q)) ⟨0,by simp⟩
  refine ⟨∑ q ∈ Finset.range (m+1), K q * b ^ q,hS,fun κ w τ L hτ hw => ?_⟩
  have h2 (q : ℕ) := h1 q (Fin.append (fun _ => τ) fun _ => δ) fun k => by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [Fin.append_left] using hτ
    · simpa only [Fin.append_right] using hδ
  filter_upwards [(Finset.range (m+1)).eventually_all.mpr fun q _ => h2 q] with R h3 a V ha hV hs hd
  have hq : V.length ∈ Finset.range (m+1) := Finset.mem_range.mpr (by omega)
  have h4 := h3 _ hq (Fin.append a fun k => V.get k) (by
    intro k l
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · intro hkl
      simp only [Fin.append_left]
      exact ha.apart k l fun h => hkl (h ▸ rfl)
    · intro _ x hx y hy
      simp only [Fin.append_left,Fin.append_right] at hx hy ⊢
      exact (hd k x hx _ (List.get_mem V l) y hy).1
    · intro _ x hx y hy
      simp only [Fin.append_left,Fin.append_right] at hx hy ⊢
      rw [dist_comm]
      exact (hd l y hy _ (List.get_mem V k) x hx).2
    · intro hkl x hx y hy
      simp only [Fin.append_right] at hx hy ⊢
      have hw := List.pairwise_iff_get.mp hs.apart
      rcases lt_or_gt_of_ne (fun h : k = l => hkl (h ▸ rfl)) with h7 | h7
      · exact hw k l h7 x hx y hy
      · rw [dist_comm]
        exact hw l k h7 y hy x hx)
  rw [List.ofFn_fin_append,List.ofFn_get,Fin.prod_univ_add] at h4
  simp only [Fin.append_left,Fin.append_right] at h4
  have hP := Shape.price_nonneg (κ := κ) hτ hw
  have h5 : ∏ k, ((a k).weight * rate 1 (a k).isDouble τ) ≤ Shape.price κ w τ :=
    Finset.prod_le_prod₀ (fun k _ => mul_nonneg (Atom.weight_nonneg _) (rate_pos _ _ hτ).le)
      fun k _ => by
        rw [ha.kind k]
        exact mul_le_mul_of_nonneg_right (ha.weight k) (rate_pos _ _ hτ).le
  have h6 : ∏ k : Fin V.length, ((V.get k).weight * rate 1 (V.get k).isDouble δ) ≤ b ^ V.length := by
    refine (Finset.prod_le_prod₀ (s := Finset.univ) (fun k _ => mul_nonneg (Atom.weight_nonneg _)
      (rate_pos _ _ hδ).le) fun k _ => (?_ : _ ≤ b)).trans_eq
        (by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin])
    exact mul_le_mul ((hs.bounded _ (List.get_mem _ _)).1.trans (le_max_left _ _)) (hb1 _)
      (rate_pos _ _ hδ).le (by positivity)
  have h7 : 0 ≤ ∏ k : Fin V.length, ((V.get k).weight * rate 1 (V.get k).isDouble δ) :=
    Finset.prod_nonneg fun k _ => mul_nonneg (Atom.weight_nonneg _) (rate_pos _ _ hδ).le
  refine h4.trans ?_
  calc _ ≤ K V.length * (Shape.price κ w τ * b ^ V.length) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h5 h6 h7 hP) (hK _).le
    _ = K V.length * b ^ V.length * Shape.price κ w τ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun q => K q * b ^ q)
        (fun q _ => (mul_pos (hK q) (pow_pos hb q)).le) hq) hP

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
