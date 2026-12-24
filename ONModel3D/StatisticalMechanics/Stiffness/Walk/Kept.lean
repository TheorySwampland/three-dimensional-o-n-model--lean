module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Bond
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Tower
import ONModel3D.StatisticalMechanics.Stiffness.Retain.Agent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The powers of the potential on the retained set of a box. The spatial energy of a
higher power pays for them with a small factor, and the random price of the detours
only enters through its moments, continuity/scalar-variance/potential.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set Filter ProbabilityTheory
open Color hiding climb rise excess
open Mark (Axes)
open Retain (kept obstacle agent HasRetainedSet)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical Topology ENNReal

variable {N : ℕ+} {β t p R : ℝ} {E : Axes N} {x y : Site} {η : SpinConfiguration N}
  {Q S : Finset Site} {g : Site → ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {τ : ℝ≥0∞}

/-- A power is below a small multiple of a higher power and a large constant. -/
theorem rpow_le_split {b p : ℝ} {m : ℕ} (hb : 0 < b) (hbp : b < p) (hm : (m:ℝ) * (p - b) = b)
    (hτ : τ ≠ 0) (hτ' : τ ≠ ∞) (w : ℝ≥0∞) : w ^ b ≤ τ * w ^ p + τ⁻¹ ^ m := by
  have hρ : 1 < p / b := (one_lt_div hb).mpr hbp
  have h1 := le_add_rpow (τ := τ⁻¹ ^ m) (pow_ne_zero m (ENNReal.inv_ne_zero.mpr hτ'))
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hτ)) hρ (w ^ b)
  have h2 : (τ⁻¹ ^ m) ^ (1 - p / b) = τ := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (m:ℝ) * (1 - p / b) = -1 by
        have hb' := hb.ne'
        field_simp
        linarith, ENNReal.rpow_neg_one, inv_inv]
  rw [h2, ← ENNReal.rpow_mul, mul_div_cancel₀ p hb.ne', add_comm] at h1
  exact h1

theorem one_add_pow_le (z : ℝ≥0∞) (m : ℕ) : (1 + z) ^ m ≤ 2 ^ m * (1 + z ^ m) := by
  rcases le_total z 1 with h | h
  · calc (1 + z) ^ m ≤ (1 + 1) ^ m := by gcongr
      _ = 2 ^ m * 1 := by rw [one_add_one_eq_two, mul_one]
      _ ≤ _ := mul_le_mul_right le_self_add _
  · calc (1 + z) ^ m ≤ (z + z) ^ m := by gcongr
      _ = 2 ^ m * z ^ m := by rw [← two_mul, mul_pow]
      _ ≤ _ := mul_le_mul_right le_add_self _

/-- The bound in one environment. -/
theorem sum_kept_le {b p ε : ℝ} {m n : ℕ} (hb : 0 < b) (hbp : b < p) (hm : (m:ℝ) * (p - b) = b)
    (hε : 0 < ε) {z : Site} {Z : ℝ≥0∞} (hZ : Z ≠ ∞) {w : Site → ℝ} (hw : ∀ x, 0 ≤ w x)
    {e : ℝ≥0∞} (h : ENNReal.ofReal (∑ x ∈ move z (box n),
      (w (agent (obstacle β E t η η) x) ^ (p / 2)) ^ 2) ≤ ENNReal.ofReal ((n:ℝ) ^ 2) * e * Z) :
    ∑ x ∈ move z (box n), (if x ∈ kept β E t η then ENNReal.ofReal (w x) ^ b else 0) ≤
      ENNReal.ofReal (ε * (n:ℝ) ^ 2) * e + (move z (box n)).card *
        (ENNReal.ofReal ε⁻¹ ^ m * (2 ^ m * (1 + Z ^ m))) := by
  have hp : 0 < p := hb.trans hbp
  have h1Z : 1 + Z ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
  have h1Z' : 1 + Z ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hZ⟩
  have hε' : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  let τ := ENNReal.ofReal ε * (1 + Z)⁻¹
  have hτ : τ ≠ 0 := mul_ne_zero hε' (ENNReal.inv_ne_zero.mpr h1Z')
  have hτ' : τ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr h1Z)
  have hinv : τ⁻¹ = ENNReal.ofReal ε⁻¹ * (1 + Z) := by
    rw [ENNReal.mul_inv (.inl hε') (.inl ENNReal.ofReal_ne_top), inv_inv, ENNReal.ofReal_inv_of_pos hε]
  have h2 (x : Site) : (if x ∈ kept β E t η then ENNReal.ofReal (w x) ^ b else 0) ≤
      τ * (if x ∈ kept β E t η then ENNReal.ofReal (w x) ^ p else 0) + τ⁻¹ ^ m := by
    split_ifs
    · exact rpow_le_split hb hbp hm hτ hτ' _
    · exact zero_le
  refine (Finset.sum_le_sum fun x _ => h2 x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  refine add_le_add ?_ (mul_le_mul_right ?_ _)
  · have h3 : ∑ x ∈ move z (box n), (if x ∈ kept β E t η then ENNReal.ofReal (w x) ^ p else 0) ≤
        ENNReal.ofReal (∑ x ∈ move z (box n), (w (agent (obstacle β E t η η) x) ^ (p / 2)) ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun x _ => sq_nonneg _]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with hx
      · rw [Retain.agent_retained hx, ENNReal.ofReal_rpow_of_nonneg (hw x) hp.le,
          ← Real.rpow_natCast, ← Real.rpow_mul (hw x)]
        norm_num
      · exact zero_le
    have h4 : (1 + Z)⁻¹ * Z ≤ 1 := by
      rw [mul_comm]
      exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)
    calc _ ≤ τ * (ENNReal.ofReal ((n:ℝ) ^ 2) * e * Z) := mul_le_mul_right (h3.trans h) _
      _ = ENNReal.ofReal ε * ENNReal.ofReal ((n:ℝ) ^ 2) * e * ((1 + Z)⁻¹ * Z) := by
        simp only [τ]
        ring
      _ ≤ ENNReal.ofReal ε * ENNReal.ofReal ((n:ℝ) ^ 2) * e * 1 := mul_le_mul_right h4 _
      _ = _ := by rw [mul_one, ENNReal.ofReal_mul hε.le]
  · rw [hinv, mul_pow]
    exact mul_le_mul_right (one_add_pow_le Z m) _

/-- The powers on the retained set are paid by the energy with a small factor. -/
theorem exists_kept_le (h : Walks β E ν) (hβ : 0 < β)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (ht : HasRetainedSet β E ν t)
    {b p ε : ℝ} {m : ℕ} (hb : 0 < b) (hbp : b < p) (hp : 2 ≤ p) (hm : (m:ℝ) * (p - b) = b)
    (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (Q : Finset Site) (g : Site → ℝ), R ≠ 0 →
      (∀ x, 0 ≤ g x) → ∀ (z : Site) (n : ℕ), 1 ≤ n →
        ∑ x ∈ move z (box n), ∫⁻ η, (home β E t).indicator (fun w =>
            ENNReal.ofReal (pot β R E Q g w.1 w.2) ^ b) (x, η) ∂(shade E ν).toMeasure ≤
          ENNReal.ofReal (ε * (n:ℝ) ^ 2) * fuel β R E ν Q g p +
            (move z (box n)).card * ENNReal.ofReal C := by
  obtain ⟨Z, hZm, hZ, hsob⟩ := ht.sobolev
  obtain ⟨C₁, hC₁⟩ := hZ m
  obtain ⟨C₂, hC₂⟩ := hZ 1
  have hs := ht.stationary
  let c₀ := ENNReal.ofReal ε⁻¹ ^ m * (2 ^ m * (1 + ENNReal.ofReal C₁))
  have hc₀ : c₀ ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩))
  refine ⟨c₀.toReal, ENNReal.toReal_nonneg, fun R Q g hR hg z n hn => ?_⟩
  rw [ENNReal.ofReal_toReal hc₀]
  have hkm (x : Site) : MeasurableSet {η : SpinConfiguration N | x ∈ kept β E t η} :=
    hs.measurable_kept x
  have hpm := measurable_pot hβ.le R E Q g
  have hZfin : ∀ᵐ η ∂(shade E ν).toMeasure, Z z n η ≠ ∞ := by
    have h1 := hC₂ z n hn
    simp only [pow_one] at h1
    filter_upwards [ae_lt_top (hZm z n) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)] with η hη
    exact hη.ne
  let W (k : ℕ) := boxedLoss hβ.le E (push β R E Q g) k
  have hWm (k : ℕ) (y : Site) : Measurable (W k y) :=
    measurable_boxedLoss hβ.le E (measurable_push hβ.le R E Q g) k y
  have hW0 (k : ℕ) (x : Site) (η : SpinConfiguration N) : 0 ≤ W k x η :=
    boxedLoss_nonneg hβ.le E _ k x η
  let A (k : ℕ) (η : SpinConfiguration N) := ∑ x ∈ move z (box n),
    (if x ∈ kept β E t η then ENNReal.ofReal (W k x η) ^ b else 0)
  have hAm (k : ℕ) : Measurable (A k) := Finset.measurable_fun_sum _ fun x _ =>
    Measurable.ite (hkm x) ((hWm k x).ennreal_ofReal.pow_const b) measurable_const
  have hbound (k : ℕ) : ∫⁻ η, A k η ∂(shade E ν).toMeasure ≤
      ENNReal.ofReal (ε * (n:ℝ) ^ 2) * fuel β R E ν Q g p + (move z (box n)).card * c₀ := by
    let e (η : SpinConfiguration N) := Retain.energy β E η fun x => W k x η ^ (p / 2)
    have hm1 : Measurable fun η => ((move z (box n)).card : ℝ≥0∞) *
        (ENNReal.ofReal ε⁻¹ ^ m * (2 ^ m * (1 + Z z n η ^ m))) :=
      ((((measurable_const.add ((hZm z n).pow_const m)).const_mul _).const_mul _).const_mul _)
    refine le_trans (b := ∫⁻ η, (ENNReal.ofReal (ε * (n:ℝ) ^ 2) * e η + (move z (box n)).card *
      (ENNReal.ofReal ε⁻¹ ^ m * (2 ^ m * (1 + Z z n η ^ m)))) ∂(shade E ν).toMeasure)
        (lintegral_mono_ae ?_) ?_
    · filter_upwards [hsob, hZfin] with η h1 h2
      refine sum_kept_le hb hbp hm hε h2 (fun x => hW0 k x η)
        (h1 (fun x => W k x η ^ (p / 2)) ?_ z n hn)
      refine summable_of_ne_finset_zero (s := box k) fun x hx => ?_
      have h3 : W k x η = 0 := boxedLoss_out hβ.le E _ hx η
      rw [h3, Real.zero_rpow (by linarith : p / 2 ≠ 0)]
      simp
    · rw [lintegral_add_right _ hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine add_le_add (mul_le_mul_right (h.lintegral_energy_le hβ hp hi hR hg k) _) ?_
      rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
        lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
        lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by norm_num)),
        lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      exact mul_le_mul_right (mul_le_mul_right (mul_le_mul_right
        (add_le_add le_rfl (hC₁ z n hn)) _) _) _
  have hind (x : Site) (η : SpinConfiguration N) : (home β E t).indicator (fun w =>
      ENNReal.ofReal (pot β R E Q g w.1 w.2) ^ b) (x, η) =
        if x ∈ kept β E t η then ENNReal.ofReal (pot β R E Q g x η) ^ b else 0 :=
    indicator_apply _ _ _
  simp only [hind]
  rw [← lintegral_finsetSum _ fun x _ => Measurable.ite (hkm x)
    ((hpm x).ennreal_ofReal.pow_const b) measurable_const]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) ((lintegral_liminf_le hAm).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall (f := atTop) hbound).frequently))
  filter_upwards [h.tendsto_boxedLoss (Q := Q) hβ hi hR hg] with η h3
  refine Tendsto.liminf_eq (tendsto_finsetSum _ fun x _ => ?_) |>.symm
  split_ifs
  · exact (ENNReal.continuous_rpow_const.tendsto _).comp (ENNReal.tendsto_ofReal (h3 x))
  · exact tendsto_const_nhds

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
