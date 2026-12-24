module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Scaled
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Shallow
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Load
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tame
import ONModel3D.StatisticalMechanics.Stiffness.Cut.Input
import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.SpreadBox
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! At l centres with mutual distances of the order of the scale s, no centre is
good with probability at most exp (-1.9 l s). Every bad centre has a weighted
cost of the amplitudes above the threshold for one of finitely many weights,
unless the means at the ends of the paths are deep, and the surroundings of the
centres are disjoint, continuity/span.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory PhaseDiagram
open Color (amplitude IsAligned)
open Mark (Axes)
open scoped Classical InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {E : Axes N}

/-- Boxes around distant centres are disjoint. -/
theorem disjoint_surroundings {c c' : Site} {s D : ℝ} {ρ : ℕ} (hρ : (ρ : ℝ) ≤ s / 3) (hD : 3 * D < s)
    (h : s - D ≤ dist c c') : Disjoint (move c (box ρ)) (move c' (box ρ)) := by
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  have h1 := Scalar.mem_cell_iff.mp hx
  have h2 := Scalar.mem_cell_iff.mp hx'
  have h3 := dist_triangle_left c c' x
  linarith only [h, h1, h2, h3, hρ, hD]

/-- The probability of the bad centres at one scale. -/
theorem real_bad_le {a ζ s ε P D : ℝ} {l q n H K : ℕ} (hβ : 0 < β) (hζ : 0 < ζ)
    (hsc : Scaled ζ a (bondCost β) s q n H K ⌊s / 3⌋₊)
    (hp : ∀ᵐ σ ∂ν.toMeasure, IsInner (amplitude E.p σ) ∧ ∀ x, 0 < Color.magnet β 0 (amplitude E.p σ) x)
    (hq : ∀ᵐ σ ∂ν.toMeasure, IsInner (amplitude E.q σ) ∧ ∀ x, 0 < Color.magnet β 0 (amplitude E.q σ) x)
    (hload : ∀ (d : Fin l → Site → ℝ) (U : Fin l → Finset Site),
      (∀ i j, i ≠ j → Disjoint (U i) (U j)) → (∀ i y, d i y ∈ Set.Icc (0:ℝ) 1) →
        (∀ i, ∑ y ∈ U i, d i y ≤ a * s) →
          ν.toMeasure.real {σ | ∀ i, 77 / 20 ≤ ∑ y ∈ U i, d i y * expense E s σ y} ≤ ε)
    (hdeep : ∀ (c : Site) (S : Finset Site), S ⊆ move c (box ⌊1 * s⌋₊) → S.card = n ^ 3 →
      ν.toMeasure.real (deep β (ζ / 8 * s) E.p S) ≤ P ∧
        ν.toMeasure.real (deep β (ζ / 8 * s) E.q S) ≤ P)
    (hD : 3 * D < s) (c : Fin l → Site) (hc : ∀ i j, i ≠ j → s - D ≤ dist (c i) (c j)) :
    ν.toMeasure.real {σ | ∀ i, ¬ Good β E ζ q H K s (c i) σ} ≤
      l * ((box H).card * (q * q)) * (P + P) + ((box H).card + 1) ^ l * ε := by
  let T := (Finset.univ : Finset (Fin l)) ×ˢ box H ×ˢ (Finset.range q ×ˢ Finset.range q)
  let S (t : Fin l × Site × ℕ × ℕ) : Finset Site := fanCube (lane (c t.1 + t.2.1) t.2.2) 0 1 n
  let Z (t : Fin l × Site × ℕ × ℕ) : Set (SpinConfiguration N) :=
    deep β (ζ / 8 * s) E.p (S t) ∪ deep β (ζ / 8 * s) E.q (S t)
  let U (i : Fin l) : Finset Site := move (c i) (box ⌊s / 3⌋₊)
  let X : Finset (Fin l → Option Site) := Fintype.piFinset fun _ => Finset.insertNone (box H)
  let W (χ : Fin l → Option Site) : Set (SpinConfiguration N) :=
    {σ | ∀ i, 77 / 20 ≤ ∑ y ∈ U i, centreWeight ζ (c i) K q n (χ i) y * expense E s σ y}
  have hs := hsc.pos
  have hcard (t : Fin l × Site × ℕ × ℕ) : ((S t).card : ℝ) = (n:ℝ) ^ 3 := by
    rw [card_fanCube (.inl rfl)]
    push_cast
    rfl
  have hsub : ∀ᵐ σ ∂ν.toMeasure, σ ∈ {σ | ∀ i, ¬ Good β E ζ q H K s (c i) σ} →
      σ ∈ (⋃ t ∈ T, Z t) ∪ ⋃ χ ∈ X, W χ := by
    filter_upwards [hp, hq] with σ h1 h2 h3
    by_cases hZ : σ ∈ ⋃ t ∈ T, Z t
    · exact .inl hZ
    right
    simp only [Set.mem_iUnion, not_exists] at hZ
    have h4 (i : Fin l) := centre_cases hβ h1 h2 hs hζ hsc.side hsc.length hsc.inner hsc.outer hsc.bond
      (c i) (fun v hv j hj => by
        have h5 := hZ (i, v, j) (Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_product.mpr ⟨hv, hj⟩⟩)
        simp only [Z, deep, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, hcard] at h5
        exact ⟨h5.1.le, h5.2.le⟩) (h3 i)
    choose χ hχ hχ' using h4
    exact Set.mem_iUnion₂.mpr ⟨χ, Fintype.mem_piFinset.mpr hχ, hχ'⟩
  have hZ (t : Fin l × Site × ℕ × ℕ) (ht : t ∈ T) : ν.toMeasure.real (Z t) ≤ P + P := by
    obtain ⟨-, ht2⟩ := Finset.mem_product.mp ht
    obtain ⟨hv, hj⟩ := Finset.mem_product.mp ht2
    have h1 : S t ⊆ move (c t.1) (box ⌊1 * s⌋₊) := by
      refine (fanCube_subset (.inl rfl) _ _ _).trans ((lane_subset hj _).trans
        (move_near_subset hv (hsc.outer.trans (Nat.floor_mono ?_))))
      linarith only [hs]
    have h2 := hdeep (c t.1) (S t) h1 (card_fanCube (.inl rfl))
    exact (measureReal_union_le _ _).trans (add_le_add h2.1 h2.2)
  have hW (χ : Fin l → Option Site) (hχ : χ ∈ X) : ν.toMeasure.real (W χ) ≤ ε := by
    refine hload (fun i => centreWeight ζ (c i) K q n (χ i)) U
      (fun i j hij => disjoint_surroundings hsc.radius hD (hc i j hij))
      (fun i => centreWeight_mem hζ hsc.side hsc.length hsc.weight (c i) (χ i)) fun i => ?_
    exact (sum_centreWeight hsc.side hsc.length hsc.inner hsc.outer (c i)
      (Fintype.mem_piFinset.mp hχ i)).trans hsc.load
  have h1 : ν.toMeasure.real (⋃ t ∈ T, Z t) ≤ l * ((box H).card * (q * q)) * (P + P) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hZ).trans_eq ?_)
    simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range,
      nsmul_eq_mul]
    push_cast
    rfl
  have h2 : ν.toMeasure.real (⋃ χ ∈ X, W χ) ≤ ((box H).card + 1) ^ l * ε := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hW).trans_eq ?_)
    simp only [X, Fintype.card_piFinset, Finset.card_insertNone, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    ((measureReal_union_le _ _).trans (add_le_add h1 h2))

/-- Distant centres are rarely all bad. -/
theorem isLocal (hβ : 0 < β) (hν : IsPhase β ν) (hE : IsAligned E ν) : IsLocal β ν E := by
  have hN := Cut.two_le_of_axes E
  have hpq : 0 < ⟪E.q, magnetization ν⟫_ℝ := hE.equal ▸ hE.positive
  intro ζ hζ
  obtain ⟨a, ha, hload⟩ := exists_load N hβ.le
  obtain ⟨q, hq, ε, hε, hsc⟩ := exists_scaled hζ ha (bondCost_nonneg hβ)
  refine ⟨q, fun H K l D => ?_⟩
  obtain ⟨r₁, hr₁⟩ := isShallow hN hβ hν E.norm_p hE.positive 1 (ε ^ 3) (2 * l + 1) (ζ / 8) one_pos
    (by positivity) (by positivity) (by positivity)
  obtain ⟨r₂, hr₂⟩ := isShallow hN hβ hν E.norm_q hpq 1 (ε ^ 3) (2 * l + 1) (ζ / 8) one_pos
    (by positivity) (by positivity) (by positivity)
  let G : ℝ := l * ((box H).card * (q * q)) * 2 + ((box H).card + 1) ^ l
  have hG : 0 < G := by positivity
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp ((hsc H K).and ((eventually_ge_atTop r₁).and
    ((eventually_ge_atTop r₂).and ((eventually_gt_atTop (3 * D)).and (eventually_ge_atTop (100 * G))))))
  refine ⟨max s₀ 1, lt_max_of_lt_right one_pos, fun s hs c hc => ?_⟩
  obtain ⟨⟨n, hn, hscale⟩, h1, h2, h3, h4⟩ := hs₀ s ((le_max_left _ _).trans hs)
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · refine measureReal_le_one.trans_eq ?_
    simp
  have hs0 := hscale.pos
  have hn3 : ε ^ 3 * s ^ 3 ≤ (n:ℝ) ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hn 3
  have hmain := real_bad_le hβ hζ hscale (ae_regular hN hβ hν (u := unitSpin E.p E.norm_p) hE.positive)
    (ae_regular hN hβ hν (u := unitSpin E.q E.norm_q) hpq) (hload ν hν.gibbs E l s hs0)
    (fun c S hS hcard => by
      have h5 : ε ^ 3 * s ^ 3 ≤ (S.card : ℝ) := by rw [hcard]; exact_mod_cast hn3
      exact ⟨hr₁ s h1 c S hS h5, hr₂ s h2 c S hS h5⟩) h3 c hc
  refine hmain.trans ?_
  have hl1 : (1:ℝ) ≤ l := Nat.one_le_cast.mpr hl
  have h5 : Real.exp (-((2 * l + 1) * s)) ≤ Real.exp (-(191 / 100 * l * s)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ?_ hs0.le))
    linarith only [hl1]
  have h6 : G ≤ Real.exp (1 / 100 * l * s) := by
    have h7 := Real.add_one_le_exp (1 / 100 * l * s)
    have h8 := mul_le_mul_of_nonneg_right hl1 hs0.le
    linarith only [h4, h7, h8]
  have h7 := mul_le_mul_of_nonneg_left h5 (show (0:ℝ) ≤ l * ((box H).card * (q * q)) * 2 by positivity)
  have h8 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (-(191 / 100 * l * s))).le
  rw [← Real.exp_add, show 1 / 100 * l * s + -(191 / 100 * l * s) = -(19 / 10 * l * s) by ring] at h8
  simp only [G] at h8
  linarith only [h7, h8]

/-- Under an event of probability at least exp (-1.85 l s) some centre is good up to a
small conditional probability. -/
theorem isLocalGiven (hβ : 0 < β) (hν : IsPhase β ν) (hE : IsAligned E ν) : IsLocalGiven β ν E := by
  intro ζ hζ
  obtain ⟨J, hJ⟩ := isLocal hβ hν hE ζ hζ
  refine ⟨J, fun H K l D ε hl hε => ?_⟩
  obtain ⟨s₀, hs₀, h⟩ := hJ H K l D
  refine ⟨max s₀ (20 / ε), lt_max_of_lt_left hs₀, fun s hs c hc A hA => ?_⟩
  have h1 := h s ((le_max_left _ _).trans hs) c hc
  have hs1 := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hs)
  have hsp : 0 < s := hs₀.trans_le ((le_max_left _ _).trans hs)
  have hl1 : (1:ℝ) ≤ l := Nat.one_le_cast.mpr hl
  refine (measureReal_mono Set.inter_subset_right).trans (h1.trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hA hε.le)
  have h2 : 1 ≤ ε * Real.exp (1 / 20 * l * s) := by
    have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / 20 * l * s)) hε.le
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl1 hsp.le) hε.le
    linarith only [h3, h4, hs1, hε]
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(19 / 10 * l * s))).le
  rw [one_mul, mul_assoc ε, ← Real.exp_add,
    show 1 / 20 * l * s + -(19 / 10 * l * s) = -(37 / 20 * l * s) by ring] at h3
  exact h3

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
