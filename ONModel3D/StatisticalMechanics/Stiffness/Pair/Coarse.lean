module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Family
import Mathlib.Tactic.Linarith

/-! The difference of the potential and its finite rank approximation, paired with
the quadrant derivatives of a rough prediction, is bounded by a power of the size of
the partition only, continuity/scalar-variance/slice.md, section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open Color (shade cover)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (bulk sample Within FiniteRank
  Partition smoothed slab)
open Cut (extent inset band)
open Mark (Axes)
open Walk (speed)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : ℕ → SpinConfiguration N → ℝ} {ℓ : RealTest → ℝ} {K : Site → SpinConfiguration N → ℝ}
  {w : ℝ → ℕ → Finset Site → ℝ} {C : ℝ} {D V : ℝ → ℕ → Site → SpinConfiguration N → ℝ}
  {M L : ℕ} {χ g : RealTest}

/-- In a macroscopic box the band is contained in a slab at the plane. -/
theorem eventually_band (M : ℕ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0:ℝ) (1/4)) : ∀ᶠ R : ℕ in atTop,
    ∀ x ∈ box (M * R), x ∈ band (extent R) (inset ε R) → |(x 0 : ℝ) - 0| ≤ 2 * ε * R := by
  filter_upwards [Cut.eventually_mul_le_extent (M + 2), eventually_ge_atTop ⌈1 / ε⌉₊,
    eventually_ge_atTop 1] with R h1 h2 hR x hx hb
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hε0 := hε.1
  have h3 : 1 ≤ ε * R := by
    have h4 : 1 / ε ≤ R := (Nat.le_ceil _).trans (by exact_mod_cast h2)
    rwa [div_le_iff₀' hε0] at h4
  have h5 : (inset ε R : ℝ) ≤ 2 * ε * R := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ ε * R)).le
    rw [inset]
    linarith
  have h6 : (inset ε R : ℝ) < 2 * R := by
    refine h5.trans_lt ?_
    nlinarith [hε.2]
  have h7 (i : Fin 3) : |(x i : ℝ)| ≤ M * R := by exact_mod_cast Cut.mem_box.mp hx i
  obtain ⟨h8, h9⟩ := hb
  have h10 := (Cut.rim_le_iff.mp h8).1
  have h11 : (0:ℝ) ≤ x 0 := by exact_mod_cast h10
  have h12 : (x 0 : ℝ) ≤ inset ε R := by
    by_contra hn
    push Not at hn
    refine absurd h9 (not_le.mpr ?_)
    refine Int.lt_iff_add_one_le.mpr (Cut.rim_le_iff.mpr ?_)
    have hn' : (inset ε R : ℤ) < x 0 := by exact_mod_cast hn
    have hc (t : ℝ) (ht : |t| ≤ M * R) : (inset ε R : ℝ) < extent R - |t| := by linarith
    have g0 : (inset ε R : ℤ) < extent R - x 0 := by
      have := hc _ (h7 0)
      rw [abs_of_nonneg h11] at this
      exact_mod_cast this
    have g1 : (inset ε R : ℤ) < extent R - |x 1| := by exact_mod_cast hc _ (h7 1)
    have g2 : (inset ε R : ℤ) < extent R - |x 2| := by exact_mod_cast hc _ (h7 2)
    exact ⟨by omega, by omega, by omega, by omega⟩
  rw [sub_zero, abs_of_nonneg h11]
  exact h12.trans h5

/-- The potential is at most of the order of the scale at every environment. -/
theorem abs_bulk_le_scale (hβ : 0 ≤ β) (hg : ∀ x, |g x| ≤ 1) {R : ℕ} (hR : 1 ≤ R) (x : Site)
    (η : SpinConfiguration N) :
    |bulk β E R (box (L * R)) (sample R g) x η| ≤ (2 * L + 1) ^ 3 * R := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  refine (Strip.abs_bulk_le hβ E R _ _ x η).trans ?_
  rw [div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun y _ => hg _).trans ?_
  rw [nsmul_eq_mul, mul_one]
  exact (Cut.card_macro_le L hR).trans_eq (by ring)

theorem abs_average_le {M' R : ℕ} {ψ : RealTest} {B U : ℝ} (hB : 0 ≤ B) (hψ : ∀ x, |sample R ψ x| ≤ B)
    (hR : 1 ≤ R) {u : Site → ℝ} (hu : ∀ x, |u x| ≤ U) :
    |Compact.average M' R ψ u| ≤ B * (2 * M' + 1) ^ 3 * U := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hU : 0 ≤ U := (abs_nonneg _).trans (hu 0)
  rw [Compact.average, abs_div, abs_of_pos (by positivity : (0:ℝ) < (R:ℝ) ^ 3),
    div_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (B * U) fun x _ => ?_).trans ?_
  · rw [abs_mul]
    exact mul_le_mul (hψ x) (hu x) (abs_nonneg _) hB
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Cut.card_macro_le M' hR) (by positivity)).trans_eq ?_
    ring

/-- The difference of the potential and its finite rank approximation. -/
def coarse (β : ℝ) (E : Axes N) (M L R : ℕ) {n : ℕ} (h ψ : Fin n → RealTest) (χ g : RealTest)
    (x : Site) (η : SpinConfiguration N) : ℝ :=
  sample R χ x * (speed β E x η * (bulk β E R (box (L * R)) (sample R g) x η -
    smoothed M R h ψ (fun y => bulk β E R (box (L * R)) (sample R g) y η) x))

theorem measurable_coarse (hβ : 0 ≤ β) (M L R : ℕ) {n : ℕ} (h ψ : Fin n → RealTest)
    (χ g : RealTest) (x : Site) : Measurable (coarse β E M L R h ψ χ g x) :=
  ((Walk.measurable_speed hβ E x).mul ((Strip.measurable_bulk hβ E R _ _ x).sub
    (Finset.measurable_fun_sum _ fun j _ =>
      (measurable_average hβ E (M + 1) L R (ψ j) g).const_mul _))).const_mul _

theorem exists_coarse_bound (hβ : 0 ≤ β) (hg : ∀ x, |g x| ≤ 1) {n : ℕ} (h ψ : Fin n → RealTest) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℕ, 1 ≤ R → ∀ x (η : SpinConfiguration N),
      |coarse β E M L R h ψ χ g x η| ≤ B * R := by
  obtain ⟨c, hc, hc'⟩ := Compact.exists_sample_le χ
  choose a ha ha' using fun j => Compact.exists_sample_le (h j)
  choose b hb hb' using fun j => Compact.exists_sample_le (ψ j)
  let U : ℝ := (2 * L + 1) ^ 3
  refine ⟨c * (U + ∑ j, a j * (b j * (2 * (M + 1 : ℕ) + 1) ^ 3 * U)), by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
      mul_nonneg (ha j) (mul_nonneg (mul_nonneg (hb j) (by positivity :
        (0:ℝ) ≤ (2 * (M + 1 : ℕ) + 1) ^ 3)) (by positivity : (0:ℝ) ≤ U))
    positivity, fun R hR x η => ?_⟩
  have h1 := abs_bulk_le_scale (E := E) (L := L) hβ hg hR
  rw [coarse, abs_mul, abs_mul, mul_assoc]
  refine mul_le_mul (hc' R x) ((mul_le_of_le_one_left (abs_nonneg _) (abs_speed hβ E x η)).trans ?_)
    (by positivity) hc
  refine (abs_sub _ _).trans ?_
  rw [add_mul]
  refine add_le_add (h1 x η) ?_
  rw [smoothed, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_assoc]
  refine mul_le_mul (ha' j R x) ?_ (abs_nonneg _) (ha j)
  refine (abs_average_le (hb j) (hb' j R) hR fun y => h1 y η).trans_eq ?_
  ring

/-- The pairing of the difference is small for a fine partition. -/
theorem Cuts.coarse_le (hc : Cuts β E ν F ℓ K w C D V) (hβ : 0 ≤ β) (ht : IsTranslationInvariant ν)
    (hr : FiniteRank β E ν) (hg : ∀ x, |g x| ≤ 1) (M : ℕ) (χ : RealTest) : ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ (n : ℕ) (h ψ : Fin n → RealTest), Partition κ M h ψ →
        ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ θ : ℝ, 0 < θ → ∀ᶠ R : ℕ in atTop,
          (∀ x ∈ box (M * R), Integrable (fun η => coarse β E M L R h ψ χ g x η * D ε R x η)
            (shade E ν).toMeasure) ∧
          |act E ν R (box (M * R)) (coarse β E M L R h ψ χ g) (D ε R)| ≤
            C₂ * κ ^ (1/64 : ℝ) + θ := by
  classical
  obtain ⟨c, hc0, hc'⟩ := Compact.exists_sample_le χ
  let κ₄ := ∫ η, K 0 η ^ 4 ∂(shade E ν).toMeasure
  obtain ⟨Cr, hCr, hrank⟩ := hr L M κ₄
  refine ⟨√(2 * C * Cr) * c, by positivity, fun κ hκ hκ1 n h ψ hP ε hε θ hθ => ?_⟩
  obtain ⟨B, hB, hB'⟩ := exists_coarse_bound (E := E) (M := M) (L := L) (χ := χ) hβ hg h ψ
  have hε0 := hε.1
  have hsmall : ∀ᶠ R : ℕ in atTop, B ≤ θ * (R:ℝ) ^ (1/2 : ℝ) :=
    (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hθ).eventually_ge_atTop B
  filter_upwards [hrank (2 * ε) κ (by positivity) (by linarith [hε.2]) hκ hκ1 n h ψ hP,
    eventually_band M hε, eventually_ge_atTop 1, hsmall,
    isFlux_of_budget hc.weight hc.nonneg hε0 (hc.budget ε hε),
    isOff_of_budget (hc.budget ε hε) 1] with R h1 h2 hR h3 h4 h5
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hKm (x : Site) := moderate_weight hc.weight ht x
  let v (x : Site) (η : SpinConfiguration N) := coarse β E M L R h ψ χ g x η
  have hvm (x : Site) : Measurable (v x) := measurable_coarse hβ M L R h ψ χ g x
  have hvb (x : Site) (η : SpinConfiguration N) : |v x η| ≤ B * R := hB' R hR x η
  have hvi (x : Site) : Integrable (fun η => v x η * D ε R x η) (shade E ν).toMeasure :=
    h4.integrable hc.weight ht x (hvm x) (hvb x)
  let d (x : Site) (σ : SpinConfiguration N) := bulk β E R (box (L * R)) (sample R g) x σ -
    smoothed M R h ψ (fun y => bulk β E R (box (L * R)) (sample R g) y σ) x
  have h6 := h1 _ _ (source_sample le_rfl hg) 0 0 (fun x σ => K x (cover E σ)) fun x => by
    have h7 (σ : SpinConfiguration N) : K x (cover E σ) ^ 4 = |K x (cover E σ)| ^ 4 :=
      ((by decide : Even 4).pow_abs _).symm
    refine ⟨?_, ?_⟩
    · rw [← integrable_norm_rpow_iff (hKm x).measurable (by norm_num) (by norm_num)]
      refine ((hKm x).integrable 4).congr (ae_of_all _ fun σ => ?_)
      simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat]
      exact_mod_cast (Real.rpow_natCast |K x (cover E σ)| 4).symm
    · simp only [h7]
      exact (hKm x).le 4
  rw [div_le_iff₀ (by positivity)] at h6
  let p (x : Site) : Prop := |(x 0 : ℝ) - 0| ≤ 2 * ε * R
  have hp1 : (box (M * R)).filter p = slab (M * R) 0 0 (2 * ε * R) := rfl
  refine ⟨fun x _ => hvi x, ?_⟩
  rw [act_split p]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have hin (x : Site) : Integrable (fun σ => K x (cover E σ) ^ 2 * d x σ ^ 2) ν.toMeasure := by
      have h8 := (hKm x).memLp_two.integrable_sq
      have hdm : Measurable (d x) := (Strip.measurable_bulk hβ E R _ _ x).sub
        (Finset.measurable_fun_sum _ fun j _ =>
          (measurable_average hβ E (M + 1) L R (ψ j) g).const_mul _)
      have hdb : ∃ b, ∀ σ, |d x σ| ≤ b := by
        obtain ⟨b₁, hb₁⟩ : ∃ b, ∀ σ : SpinConfiguration N,
            |smoothed M R h ψ (fun y => bulk β E R (box (L * R)) (sample R g) y σ) x| ≤ b := by
          choose b hb using fun j => exists_average_bound hβ E (M + 1) L R (ψ j) g
          refine ⟨∑ j, |sample R (h j) x| * b j, fun σ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => ?_)⟩
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hb j σ) (abs_nonneg _)
        exact ⟨_, fun σ => (abs_sub _ _).trans
          (add_le_add (abs_bulk_le_scale hβ hg hR x σ) (hb₁ σ))⟩
      obtain ⟨b, hb⟩ := hdb
      refine h8.mul_bdd (c := b ^ 2) (hdm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun σ => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb σ) 2
    have hle (x : Site) (σ : SpinConfiguration N) : (K x (cover E σ) * v x (cover E σ)) ^ 2 ≤
        c ^ 2 * (K x (cover E σ) ^ 2 * d x σ ^ 2) := by
      have h9 : v x (cover E σ) = sample R χ x * (speed β E x σ * d x σ) := by
        simp only [v, coarse, d, Decouple.speed_cover, Strip.bulk_cover]
      have h10 : |v x (cover E σ)| ≤ c * |d x σ| := by
        rw [h9, abs_mul, abs_mul]
        exact mul_le_mul (hc' R x) (mul_le_of_le_one_left (abs_nonneg _) (abs_speed hβ E x σ))
          (by positivity) hc0
      have h11 := pow_le_pow_left₀ (abs_nonneg _) h10 2
      rw [sq_abs, mul_pow, sq_abs] at h11
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left h11 (sq_nonneg (K x (cover E σ)))]
    have hfourth (x : Site) := (weight_fourth hc.weight ht x
      (MemLp.of_bound (hvm x).aestronglyMeasurable (B * R) (ae_of_all _ (hvb x)))).1
    have h12 := h4.act_le (Z := (box (M * R)).filter p) (u := v) hc.weight
      (div_nonneg hc.nonneg hε0.le) hR (A := c ^ 2 * (Cr * (2 * ε) * κ ^ ((1:ℝ)/32))) (by positivity)
      (fun x _ => hfourth x) (by
        rw [hp1]
        calc _ ≤ ∑ x ∈ slab (M * R) 0 0 (2 * ε * R), c ^ 2 *
              ∫ σ, K x (cover E σ) ^ 2 * d x σ ^ 2 ∂ν.toMeasure := by
              refine Finset.sum_le_sum fun x _ => ?_
              rw [Color.integral_shade E ν (G := fun η => (K x η * v x η) ^ 2)
                (hfourth x).integrable_sq.aestronglyMeasurable, ← integral_const_mul]
              exact integral_mono_of_nonneg (ae_of_all _ fun σ => sq_nonneg _)
                ((hin x).const_mul _) (ae_of_all _ (hle x))
          _ ≤ c ^ 2 * (Cr * (2 * ε) * κ ^ ((1:ℝ)/32) * (R:ℝ) ^ 3) := by
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left h6 (sq_nonneg c)
          _ = _ := by ring)
    refine h12.2.trans (le_of_eq ?_)
    have h13 : C / ε * (c ^ 2 * (Cr * (2 * ε) * κ ^ ((1:ℝ)/32))) =
        (2 * C * Cr) * (c * κ ^ (1/64 : ℝ)) ^ 2 := by
      have h14 : κ ^ ((1:ℝ)/32) = (κ ^ (1/64 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hκ.le]
        norm_num
      rw [h14]
      field_simp
    rw [h13, Real.sqrt_mul (by have := hc.nonneg; positivity), Real.sqrt_sq (by positivity)]
    ring
  · refine abs_act_le ?_ hR
    have h7 := h5.pair_le (Z := (box (M * R)).filter fun x => ¬p x) (u := v) (m := B * R) (by positivity)
      (fun x hx hb => (Finset.mem_filter.mp hx).2 (h2 x (Finset.mem_filter.mp hx).1 hb))
      (fun x _ => MemLp.of_bound (hvm x).aestronglyMeasurable (B * R) (ae_of_all _ (hvb x)))
      fun x _ => by
        refine (integral_mono_of_nonneg (ae_of_all _ fun η => sq_nonneg _)
          (integrable_const ((B * R) ^ 2)) (ae_of_all _ fun η => ?_)).trans_eq (by simp)
        simp only
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hvb x η) 2
    refine h7.2.trans (le_trans (le_of_eq ?_) h3)
    rw [Nat.cast_one, Real.rpow_neg_one, mul_assoc, mul_inv_cancel₀ hR0.ne', mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
