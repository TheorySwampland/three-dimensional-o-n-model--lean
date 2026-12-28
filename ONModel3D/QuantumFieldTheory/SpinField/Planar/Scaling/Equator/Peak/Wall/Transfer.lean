module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Definition
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed physical starting radius produces an eighth-power factor
against the at-most fifth-order initial growth. The common comparison
constant is independent of both the radius and the normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Stress.Fixed Filter Set MeasureTheory Real
open scoped Topology

variable {b : ℝ → ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
  {T : Template b} {t a : ℕ → ℝ} {r B : ℝ}

private theorem ratio {u : ℝ} (hn : 0 < terminal u) (hr : 1 ≤ initial r u)
    {h : ℕ} (hh : 2 * initial r u ≤ h) (hh' : h ≤ terminal u) :
    (h : ℝ) / terminal u ∈ Icc r 1 := by
  have hn' : 0 < (terminal u : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨(le_div_iff₀ hn').mpr ?_, (div_le_one hn').mpr (Nat.cast_le.mpr hh')⟩
  have ht : r * terminal u < (initial r u : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs : (initial r u : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast (show initial r u + 1 ≤ h by omega)
  exact ht.le.trans hs

theorem Observed.uniform (h : Observed μ T t a r B) (hr : 0 < r) (ht : Tendsto t atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ j : ℕ, 2 * initial r (t i) ≤ j → j ≤ terminal (t i) →
      Shell.mirror μ (T.X (t i)) j ≤ T.A * a i * (B + ε) := by
  by_contra hn
  obtain ⟨k, hk, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  push Not at hbad
  choose j hj hj' hb using hbad
  let u (i : ℕ) := (j i : ℝ) / terminal (t (k i))
  have hm : ∀ᶠ i in atTop, u i ∈ Icc r 1 := by
    filter_upwards [(tendsto_terminal.comp (ht.comp hk)).eventually_gt_atTop 0,
      ((tendsto_initial hr).comp (ht.comp hk)).eventually_ge_atTop 1] with i hi hi'
    exact ratio hi hi' (hj i) (hj' i)
  obtain ⟨v, hv, l, hl, hu⟩ := isCompact_Icc.tendsto_subseq' hm.frequently
  have hs := h.mirror (k ∘ l) (j ∘ l) (hk.comp hl.tendsto_atTop)
    (Eventually.of_forall fun i => ⟨hj _, hj' _⟩) v hv hu ε hε
  obtain ⟨i, hi⟩ := hs.exists
  exact (hb (l i)).not_ge hi

def factor (D : Transfer μ) (T : Template b) : ℝ := T.A * D.D * T.A

theorem factor_pos (D : Transfer μ) (T : Template b) : 0 < factor D T :=
  mul_pos (mul_pos T.pos D.pos) T.pos

private theorem transfer (D : Transfer μ) (h : Observed μ T t a r B)
    (hr : r ∈ Ioc 0 (1 / 4)) (ht : Tendsto t atTop atTop)
    (ha : ∀ᶠ i in atTop, 0 < a i) (hB : 0 ≤ B) :
    ∀ᶠ i in atTop, b (t i) / a i ≤ factor D T * (2 * r ^ 3 + B) := by
  have hr₀ := hr.1
  have hA := T.pos
  have hD := D.pos
  filter_upwards [ht.eventually T.bounded, ht.eventually (T.localize r hr₀),
    ht.eventually T.read, ((tendsto_initial hr₀).comp ht).eventually D.estimate,
    (tendsto_terminal.comp ht).eventually_gt_atTop 0, h.wall,
    h.uniform hr₀ ht (pow_pos hr₀ 3), ha] with i hb hx hv he hn hs hm ha'
  let n := terminal (t i)
  let m := initial r (t i)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmn : (m : ℝ) ≤ r * (n : ℝ) := Nat.floor_le (mul_nonneg hr₀.le hn'.le)
  have hmn' : 2 * m ≤ n := by
    have hh : 2 * (m : ℝ) ≤ n := by
      linarith only [hmn, mul_le_mul_of_nonneg_right hr.2 hn'.le, hn']
    exact_mod_cast hh
  have hi : (m : ℝ) ^ (8 : ℝ) * prediction (T.X (t i)) m ≤
      (n : ℝ) ^ 8 * (T.A * a i * r ^ 3) := by
    rw [show (8 : ℝ) = ↑(8 : ℕ) by norm_num, Real.rpow_natCast]
    refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (m : ℝ) ^ 8)).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg m) hmn 8) (by positivity)).trans_eq ?_
    field_simp
  have hT := he n hmn' (T.X (t i)) hb hx
    ((n : ℝ) ^ 8 * (T.A * a i * (B + r ^ 3))) (by positivity) (by
      intro j hj hj'
      rw [show (8 : ℝ) = ↑(8 : ℕ) by norm_num, Real.rpow_natCast]
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg j) (Nat.cast_le.mpr hj') 8)
        (hm _ hj hj') (Shell.mirror_nonneg ..) (by positivity))
  rw [show (8 : ℝ) = ↑(8 : ℕ) by norm_num, Real.rpow_natCast] at hT
  have hh := hT.trans (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) hD.le)
  apply (div_le_iff₀ ha').mpr
  apply le_of_mul_le_mul_left _ (pow_pos hn' 8)
  refine (mul_le_mul_of_nonneg_left hv (pow_pos hn' _).le).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hh hA.le).trans_eq (by unfold factor; ring)

theorem Observed.small (D : Transfer μ) (h : Observed μ T t a r B)
    (hr : r ∈ Ioc 0 (1 / 4)) (ht : Tendsto t atTop atTop)
    (ha : ∀ᶠ i in atTop, 0 < a i) (hB : 0 ≤ B)
    {θ : ℝ} (hθ : r ≤ θ / (4 * factor D T)) :
    ∀ᶠ i in atTop, b (t i) / a i ≤ θ / 2 + factor D T * B := by
  have hc := factor_pos D T
  have hr' : r ≤ 1 := by linarith only [hr.2]
  have hp : r ^ 3 ≤ r := pow_le_of_le_one hr.1.le hr' (by norm_num)
  rw [le_div_iff₀ (by positivity)] at hθ
  filter_upwards [transfer D h hr ht ha hB] with i hi
  linarith only [hi, hθ, mul_le_mul_of_nonneg_left hp hc.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
