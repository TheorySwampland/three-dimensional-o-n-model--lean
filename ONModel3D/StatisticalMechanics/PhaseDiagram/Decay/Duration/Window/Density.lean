module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Finite

/-! Passing a single permutation mass to the upper limit over the tori. A single fixed
choice of directions suffices for boundedness and may be reused on any collection of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter MeasureTheory
open Selector
open Selector.Circle
open scoped Classical Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Finset
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)

variable {n : ℕ} {m : Fin N} {f : Fin n → Fin N → ℝ}

/-- Distinct fixed null directions and a further direction separated from all of them. -/
theorem fixed_directions (hij : i ≠ j) (hm : m ≠ i) (hjm : j ≠ m) (n : ℕ) :
    ∃ (f : Fin n → Fin N → ℝ) (g : Fin N → ℝ),
      (∀ l, ∑ a ∈ univ.erase i, f l a ^ 2 = 1) ∧ ∑ a ∈ univ.erase i, g a ^ 2 = 1 ∧
      (∀ l, 1 ≤ skew i g (f l)) ∧ ∀ k l, k ≠ l → 0 < skew i (f k) (f l) := by
  let p (l : Fin n) : Space := EuclideanSpace.single 0 (l.val : ℝ)
  have hp (k l : Fin n) (hkl : k ≠ l) : p k ≠ p l := by
    intro he
    have he' := congrArg (fun y : Space => y 0) he
    simp [p] at he'
    exact hkl (Fin.ext he')
  have h1 (l) : ‖p l‖ ≤ n := by
    unfold p
    rw [PiLp.norm_single, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast l.isLt.le
  obtain ⟨c, _, hc, _, _, H⟩ := exists_direction hij.symm hm hjm n
    (L := 2 * n + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨f, g, hf, hg, hfg, he⟩ := H p hp fun k l =>
    (norm_sub_le _ _).trans (by linarith [h1 k, h1 l])
  refine ⟨f, g, hf, hg, hfg, fun k l hkl => ?_⟩
  exact pos_of_mul_pos_left (hc.trans_le (he k l hkl).1) (inv_nonneg.mpr (norm_nonneg _))

/-- The upper limit as the volume tends to infinity, at fixed lattice spacing. -/
def density (h : Threshold.BoundaryState β ν) (i j : Fin N) (R : ℕ)
    (x : Fin n → Site) (σ : Equiv.Perm (Fin n)) : ℝ :=
  limsup (fun k => Circle.load h i j k x σ / double i j ν R ^ n) atTop

theorem pack_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ)
    (f : Fin n → Fin N → ℝ) (x : Fin n → Site) :
    Tendsto (fun k => tour_pack h i j k f x univ univ / double i j ν R ^ n) atTop
      (𝓝 (Circle.word i j ν R f x univ univ)) := by
  rw [Circle.word, Finset.sdiff_self, card_empty, pow_zero, one_mul, card_univ, Fintype.card_fin]
  exact (tendsto_pack h hij f x univ univ).div_const _

theorem load_bounded (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ)
    (x : Fin n → Site) (σ : Equiv.Perm (Fin n)) :
    IsBoundedUnder (· ≤ ·) atTop (fun k => Circle.load h i j k x σ / double i j ν R ^ n) := by
  have ht := (pack_limit h hij R 0 x).const_mul (2 ^ n : ℝ)
  refine ht.isBoundedUnder_le.mono_le (.of_forall fun k => ?_)
  have h1 := Circle.load_le (f := 0) h hij k (by simp) x σ
  simp only [skew, Pi.zero_apply, zero_mul, sum_const_zero, sub_zero, prod_const_one, one_mul] at h1
  dsimp only
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h1 (pow_nonneg ((Growth.profile h hij).double_pos R).le _)

theorem density_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ)
    (x : Fin n → Site) (σ : Equiv.Perm (Fin n)) : 0 ≤ density h i j R x σ := by
  refine le_limsup_of_le (load_bounded h hij R x σ) fun b hb => ?_
  obtain ⟨k, hk⟩ := hb.exists
  exact (div_nonneg (Circle.load_nonneg h hij k x σ)
    (pow_nonneg ((Growth.profile h hij).double_pos R).le _)).trans hk

theorem density_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : ∀ l, ∑ a ∈ univ.erase i, f l a ^ 2 ≤ 1)
    (R : ℕ) (x : Fin n → Site) (σ : Equiv.Perm (Fin n)) :
    (∏ v, skew i (f v) (f (σ v))) * density h i j R x σ ≤
      2 ^ n * Circle.word i j ν R f x univ univ := by
  let p := ∏ v, skew i (f v) (f (σ v))
  have hp : 0 ≤ p := prod_nonneg fun v _ => (skew_bounds (hf _) (hf _)).1
  have hd := ((Growth.profile h hij).double_pos R).le
  rcases hp.eq_or_lt with hp0 | hp0
  · change p * _ ≤ _
    rw [← hp0, zero_mul]
    exact mul_nonneg (by positivity) (word_nonneg h hij hf hd _ _ _)
  have ht := ((pack_limit h hij R f x).const_mul (2 ^ n : ℝ)).div_const p
  rw [← le_div_iff₀' hp0, ← ht.limsup_eq]
  refine limsup_le_limsup (.of_forall fun k => ?_)
    (isBoundedUnder_of_eventually_ge (.of_forall fun k =>
      div_nonneg (Circle.load_nonneg h hij k x σ) (pow_nonneg hd n))).isCoboundedUnder_le
    ht.isBoundedUnder_le
  rw [le_div_iff₀' hp0, ← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (Circle.load_le h hij k hf x σ) (pow_nonneg hd n)

theorem density_le_fixed (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : ∀ l, ∑ a ∈ univ.erase i, f l a ^ 2 = 1)
    (hp : ∀ k l, k ≠ l → 0 < skew i (f k) (f l))
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ v, σ v ≠ v) :
    ∃ C : ℝ, 0 < C ∧ ∀ R (x : Fin n → Site),
      density h i j R x σ ≤ C * Circle.word i j ν R f x univ univ := by
  have hc : 0 < ∏ v, skew i (f v) (f (σ v)) := prod_pos fun v _ => hp v _ (hσ v).symm
  refine ⟨2 ^ n / ∏ v, skew i (f v) (f (σ v)), by positivity, fun R x => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀' hc]
  exact density_le h hij (fun l => (hf l).le) R x σ

theorem load_eventually (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ)
    (x : Fin n → Site) (σ : Equiv.Perm (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, Circle.load h i j k x σ / double i j ν R ^ n < density h i j R x σ + ε :=
  eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) (load_bounded h hij R x σ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
