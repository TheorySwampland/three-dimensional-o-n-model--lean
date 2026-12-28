module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Arc.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Principal
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Ring

/-! The first nonzero order on a monomial arc can be detected by norm
bounds. In particular the stationary range of the arc is determined
by the exponent of the principalized residual. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter Asymptotics FormalMultilinearSeries
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : ℝ → X} {u : ℕ → X} {m : ℕ}

theorem Expands.zero_below (hu : Expands g u) (hg : AnalyticAt ℝ g 0)
    (hh : g =O[𝓝 0] fun t => ‖t‖ ^ m) : ∀ k < m, u k = 0 := by
  obtain ⟨p, hp⟩ := hg
  have he : Expands g p.coeff := by simpa only [Expands, zero_add] using hasFPowerSeriesAt_iff.mp hp
  rw [hu.unique he .rfl]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hsmall : g =O[𝓝 0] fun t => ‖t‖ ^ (k+1) := by
      rcases (Nat.succ_le_iff.mpr hk).eq_or_lt with h | h
      · rwa [← h] at hh
      exact hh.trans (isLittleO_norm_pow_norm_pow h).isBigO
    have heq : p.partialSum (k+1) = fun t => p k (fun _ => t) := by
      funext t
      refine Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_self _)) ?_
      intro j hj hne
      have hlt := (Finset.mem_range_succ_iff.mp hj).lt_of_ne hne
      rw [apply_eq_pow_smul_coeff, ih j hlt (hlt.trans hk), smul_zero]
    have ht := hp.isBigO_sub_partialSum_pow (k+1)
    simp only [zero_add, heq] at ht
    have hp' : (fun t => p k (fun _ => t)) =O[𝓝 0] fun t => ‖t‖ ^ (k+1) :=
      (hsmall.sub ht).congr_left fun _ => sub_sub_cancel _ _
    exact hp'.continuousMultilinearMap_apply_eq_zero 1

theorem Expands.leading (hu : Expands g u) (hg : AnalyticAt ℝ g 0)
    (hz : ∀ k < m, u k = 0)
    (hl : (fun t => ‖t‖ ^ m) =O[𝓝 0] g) : u m ≠ 0 := by
  intro hm
  obtain ⟨p, hp⟩ := hg
  have he : Expands g p.coeff := by simpa only [Expands, zero_add] using hasFPowerSeriesAt_iff.mp hp
  rw [hu.unique he .rfl] at hz hm
  have heq (t : ℝ) : p.partialSum (m+1) t = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hzero : p.coeff j = 0 := (Finset.mem_range_succ_iff.mp hj).eq_or_lt.elim
      (fun h => h.symm ▸ hm) (hz j)
    rw [apply_eq_pow_smul_coeff, hzero, smul_zero]
  have ht := hp.isBigO_sub_partialSum_pow (m+1)
  simp only [zero_add, heq, sub_zero] at ht
  have hfreq : ∃ᶠ t : ℝ in 𝓝 0, ‖t‖ ^ m ≠ 0 := by
    have ht : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
    exact (ht.mono fun _ h => pow_ne_zero m (norm_ne_zero_iff.mpr h)).frequently.filter_mono
      nhdsWithin_le_nhds
  exact isLittleO_irrefl hfreq ((hl.trans ht).trans_isLittleO
    (isLittleO_norm_pow_norm_pow (Nat.lt_succ_self m)))

omit [NormedSpace ℝ X]

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {α : ι →₀ ℕ} {r K B : ℝ} {h : (ι → ℝ) → H} {f : (ι → ℝ) → X}
    {w : ι → ℕ} {v : ι → ℝ}

theorem Principal.force_order (hh : Principal h α r K) (hw : ∀ i, 0 < w i)
    (v : ι → ℝ) (hb : 0 ≤ B) (hf : ∀ᶠ y in 𝓝 0, ‖f y‖ ≤ B * ‖h y‖) :
    (f ∘ powerArc w v) =O[𝓝 0] fun t : ℝ => ‖t‖ ^ Finsupp.weight w α := by
  have ht := (powerArc_analytic w v 0).continuousAt.tendsto
  rw [powerArc_zero hw] at ht
  have hn := ht.norm
  rw [norm_zero] at hn
  apply IsBigO.of_bound (B * K * |mono α v|)
  filter_upwards [ht.eventually hf, hn.eventually_le_const hh.radius] with t h₁ h₂
  refine (h₁.trans (mul_le_mul_of_nonneg_left (hh.upper h₂) hb)).trans_eq ?_
  rw [mono_powerArc, abs_mul, abs_pow, norm_pow, norm_norm, Real.norm_eq_abs]
  ring

theorem Principal.force_leading (hh : Principal h α r K) (hw : ∀ i, 0 < w i)
    (hv : ∀ i, 0 < v i) (hf : ∀ᶠ y in 𝓝 0, ‖h y‖ ≤ B * ‖f y‖) :
    (fun t : ℝ => ‖t‖ ^ Finsupp.weight w α) =O[𝓝 0] (f ∘ powerArc w v) := by
  have hm : 0 < |mono α v| := abs_pos.mpr
    (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hv i).ne'))
  have ht := (powerArc_analytic w v 0).continuousAt.tendsto
  rw [powerArc_zero hw] at ht
  have hn := ht.norm
  rw [norm_zero] at hn
  apply IsBigO.of_bound (K * B / |mono α v|)
  filter_upwards [ht.eventually hf, hn.eventually_le_const hh.radius] with t h₁ h₂
  have he := (hh.lower h₂).trans (mul_le_mul_of_nonneg_left h₁ hh.constant)
  rw [mono_powerArc, abs_mul, abs_pow, ← mul_assoc] at he
  rw [Function.comp_apply, norm_pow, norm_norm, Real.norm_eq_abs, div_mul_eq_mul_div,
    le_div_iff₀ hm]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
