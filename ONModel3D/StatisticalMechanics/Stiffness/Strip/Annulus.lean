module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Measurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The energy of a potential and of the balanced potential on a thick shell, from
the energy on the dyadic shells, continuity/strip-tail.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk Source)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology
variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n L : ℕ}
  {c d₀ : ℝ}

/-- The energy of a function at one bond. -/
def rise (β : ℝ) (E : Axes N) (u : Site → SpinConfiguration N → ℝ) (e : LatticeBond)
    (η : SpinConfiguration N) : ℝ :=
  Compact.conductance β E e η * (u (target e) η - u e.1 η) ^ 2

theorem conductance_mem (hβ : 0 ≤ β) (E : Axes N) (e : LatticeBond) (η : SpinConfiguration N) :
    Compact.conductance β E e η ∈ Set.Icc 0 (2 * β) := by
  have hp (x) := height_mem hβ E η x
  have hq (x : Site) : height β 0 (amplitude E.q η) x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨height_nonneg hβ le_rfl (amplitude_nonneg' _ _) x,
      height_le_one β 0 ⟨E.q, mem_sphere_zero_iff_norm.mpr E.norm_q⟩ η x⟩
  have h (x y : Site) : height β 0 (amplitude E.q η) x * height β 0 (amplitude E.p η) y ∈
      Set.Icc (0:ℝ) 1 := ⟨mul_nonneg (hq x).1 (hp y).1,
    (mul_le_of_le_one_left (hp y).1 (hq x).2).trans (hp y).2⟩
  have h1 := h e.1 (target e)
  have h2 := h (target e) e.1
  refine ⟨mul_nonneg hβ (add_nonneg h1.1 h2.1), ?_⟩
  refine (mul_le_mul_of_nonneg_left (add_le_add h1.2 h2.2) hβ).trans_eq (by ring)

theorem rise_nonneg (hβ : 0 ≤ β) (u : Site → SpinConfiguration N → ℝ) (e : LatticeBond)
    (η : SpinConfiguration N) : 0 ≤ rise β E u e η :=
  mul_nonneg (conductance_mem hβ E e η).1 (sq_nonneg _)

theorem measurable_conductance (hβ : 0 ≤ β) (E : Axes N) (e : LatticeBond) :
    Measurable (Compact.conductance β E e) :=
  (((measurable_height' hβ E.q _).mul (measurable_height' hβ E.p _)).add
    ((measurable_height' hβ E.q _).mul (measurable_height' hβ E.p _))).const_mul β

/-- The energy of a bounded measurable function is integrable. -/
theorem integrable_rise (hβ : 0 ≤ β) {μ : Measure (SpinConfiguration N)} [IsFiniteMeasure μ]
    {u : Site → SpinConfiguration N → ℝ} (hu : ∀ x, Measurable (u x)) {B : ℝ}
    (hB : ∀ x η, |u x η| ≤ B) (e : LatticeBond) : Integrable (rise β E u e) μ := by
  have hB0 (x) (η) : 0 ≤ B := (abs_nonneg _).trans (hB x η)
  refine Integrable.of_bound ((measurable_conductance hβ E e).mul
    (((hu _).sub (hu _)).pow_const 2)).aestronglyMeasurable (2 * β * (2 * B) ^ 2)
      (ae_of_all _ fun η => ?_)
  rw [Real.norm_of_nonneg (rise_nonneg hβ u e η)]
  have h := conductance_mem hβ E e η
  refine mul_le_mul h.2 ?_ (sq_nonneg _) (h.1.trans h.2)
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
  linarith [hB (target e) η, hB e.1 η]

theorem exists_annulus (h : Shell.Decays β E ν) (hβ : 0 ≤ β) (L₀ : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ R : ℕ in atTop, ∀ Q g, Source L₀ R Q g → ∀ l : ℝ, 8 ≤ l → l ≤ (R:ℝ) ^ (201/100 : ℝ) →
      ∀ F : Finset LatticeBond, (∀ e ∈ F, l * R / 8 ≤ dist e.1 0 ∧ dist e.1 0 ≤ 8 * l * R) →
        ∑ e ∈ F, ∫ σ, rise β E (bulk β E R Q g) e σ ∂ν.toMeasure ≤
          C * R * l ^ (-(1/100) : ℝ) := by
  obtain ⟨C₀, hC⟩ := h L₀
  let C := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right _ _
  refine ⟨6 * (C * 8 ^ (1/100 : ℝ)), by positivity, ?_⟩
  have hR := (tendsto_rpow_atTop (show (0:ℝ) < 9/100 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, hR.eventually_ge_atTop 4] with R hR1 hR4 Q g hs l hl hl' F hF
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR1
  have hl0 : 0 < l := by linarith
  have hr (e) (σ) := rise_nonneg (E := E) hβ (bulk β E R Q g) e σ
  let G (k : ℕ) := F.filter fun e => 2 ^ k * (l / 8) * R ≤ dist e.1 0 ∧
    dist e.1 0 ≤ 2 * (2 ^ k * (l / 8)) * R
  have hG (k : ℕ) (hk : k ∈ Finset.range 6) :
      ∑ e ∈ G k, ∫ σ, rise β E (bulk β E R Q g) e σ ∂ν.toMeasure ≤
        C * 8 ^ (1/100 : ℝ) * R * l ^ (-(1/100) : ℝ) := by
    have hk1 : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    have hk2 : (2:ℝ) ^ k ≤ 2 ^ 5 :=
      pow_le_pow_right₀ one_le_two (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have h1 : l / 8 ≤ 2 ^ k * (l / 8) := le_mul_of_one_le_left (by positivity) hk1
    refine (hC R hR1 Q g hs (2 ^ k * (l / 8)) (by linarith) ?_ (G k) fun e he =>
      ⟨e.1, .inl rfl, (Finset.mem_filter.mp he).2⟩).trans ?_
    · have h2 : 2 ^ k * (l / 8) ≤ 4 * l := by
        have := mul_le_mul_of_nonneg_right hk2 (by positivity : 0 ≤ l / 8)
        linarith
      refine h2.trans ((mul_le_mul hR4 hl' hl0.le (zero_le_four.trans hR4)).trans_eq ?_)
      rw [Function.comp_apply, ← Real.rpow_add hR0]
      norm_num
    · have h2 : (2 ^ k * (l / 8)) ^ (-(1/100) : ℝ) ≤ 8 ^ (1/100 : ℝ) * l ^ (-(1/100) : ℝ) := by
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)).trans_eq ?_
        rw [Real.div_rpow hl0.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 8), div_inv_eq_mul,
          mul_comm]
      have h3 : C₀ * R ≤ C * R := mul_le_mul_of_nonneg_right (le_max_left _ _) hR0.le
      refine (mul_le_mul h3 h2 (by positivity) (by positivity)).trans_eq (by ring)
  have hcover (e) (he : e ∈ F) : ∃ k ∈ Finset.range 6, 2 ^ k * (l / 8) * R ≤ dist e.1 0 ∧
      dist e.1 0 ≤ 2 * (2 ^ k * (l / 8)) * R := by
    obtain ⟨h1, h2⟩ := hF e he
    by_contra hn
    push Not at hn
    have h3 (k : ℕ) (hk : k ≤ 6) : 2 ^ k * (l / 8) * R ≤ dist e.1 0 := by
      induction k with
      | zero => linarith
      | succ k ih =>
        have := hn k (Finset.mem_range.mpr (by omega)) (ih (by omega))
        rw [pow_succ]
        linarith
    have h4 : 2 * (2 ^ 5 * (l / 8)) * R < dist e.1 0 :=
      hn 5 (Finset.mem_range.mpr (by norm_num)) (h3 5 (by norm_num))
    have h5 : 2 * (2 ^ 5 * (l / 8)) * R = 8 * l * (R:ℝ) := by ring
    exact absurd h2 (not_le.mpr (h5 ▸ h4))
  have hsum : ∑ e ∈ F, ∫ σ, rise β E (bulk β E R Q g) e σ ∂ν.toMeasure ≤
      ∑ k ∈ Finset.range 6, ∑ e ∈ G k, ∫ σ, rise β E (bulk β E R Q g) e σ ∂ν.toMeasure := by
    simp only [G, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨k, hk, h⟩ := hcover e he
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => ?_) hk)
    · exact (ite_eq_left h).ge
    · split_ifs
      exacts [integral_nonneg (hr e), le_rfl]
  refine (hsum.trans (Finset.sum_le_sum hG)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
