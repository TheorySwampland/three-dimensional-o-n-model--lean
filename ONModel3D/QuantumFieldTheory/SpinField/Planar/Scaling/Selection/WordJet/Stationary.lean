module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Log
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At a fixed common depth multiple, choose the required accuracy before
the final truncation order. The terminal alphabets, word, number of legs
and two real laws can all vary along the same filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Asymptotics Filter Finset Real
open scoped Topology

variable {ι : Type*} {l : Filter ι} {t : ι → Table} {a : ι → ℝ} {B C : ℝ}

theorem length_cost (h : Meet.PositiveScale l a) (hc : 1 ≤ C)
    (hl : ∀ᶠ s in l, ((t s).legs.card : ℝ) ≤ B * Meet.window a s) :
    ∃ b : ℕ, ∀ᶠ s in l, (6*C)^((t s).legs.card+1) * (√(a s))^b ≤ 1 := by
  obtain ⟨b, hb⟩ := exists_nat_gt ((B+1) * log (6*C))
  have hc' : 1 ≤ 6*C := by linarith only [hc]
  have h₁ : ∀ᶠ s in l,
      (((t s).legs.card+1 : ℕ) : ℝ) * log (6*C) ≤ b * Meet.window a s := by
    filter_upwards [hl, h.large] with s hs hu
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb.le (zero_le_one.trans hu))
    rw [mul_right_comm (B+1), add_mul, one_mul, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (add_le_add hs hu) (log_nonneg hc')
  refine ⟨2*(b+1), ?_⟩
  filter_upwards [h.pos, h.growth b h₁, h.zero.eventually_le_const (inv_pos.mpr (exp_pos b))]
    with s hs hg ha
  rw [exp_natCast_mul, exp_log (zero_lt_one.trans_le hc')] at hg
  rw [pow_mul, sq_sqrt hs.le, pow_succ (a s), ← mul_assoc]
  exact (mul_le_mul hg ha hs.le (exp_pos _).le).trans_eq (mul_inv_cancel₀ (exp_pos _).ne')

theorem extra_power (h : Meet.PositiveScale l a) {u : ι → ℝ} {n : ℕ}
    (hu : u =O[l] fun s => a s ^ (n+1)) :
    ∀ᶠ s in l, u s ≤ a s ^ n := by
  obtain ⟨K, hK, hk⟩ := hu.exists_pos
  filter_upwards [hk.bound, h.pos, h.zero.eventually_le_const (inv_pos.mpr hK)] with s he hs hh
  rw [Real.norm_of_nonneg (pow_nonneg hs.le _), pow_succ, mul_left_comm] at he
  exact (le_abs_self _).trans (he.trans (mul_le_of_le_one_right (pow_nonneg hs.le _)
    ((mul_le_mul_of_nonneg_left hh hK.le).trans_eq (mul_inv_cancel₀ hK.ne'))))

/-- Input from the record comparison. Variation concerns the unconditioned
joint law, local marked numerators, marginals and reference pairs. The
moment test uses the original law alone, separately at each fixed order. -/
structure Window (l : Filter ι) (a : ι → ℝ) (t : ι → Table) (B C : ℝ) : Prop where
  one : 1 ≤ C
  length : ∀ᶠ s in l, ((t s).legs.card : ℝ) ≤ B * Meet.window a s
  second : ∀ᶠ s in l, (t s).Second C
  moment : ∀ m d : ℕ, ∀ᶠ s in l, (t s).moment m (√(a s))⁻¹ d * a s ≤ 1
  variation : ∀ A : ℕ, ∀ᶠ m in atTop, (fun s => (t s).variation m) =O[l] fun s => a s ^ A

theorem Window.bound (h : Window l a t B C) (ha : Meet.PositiveScale l a) (R : ℕ) :
    ∀ᶠ m in atTop,
      (fun s => (∑ j ∈ range (m+1), (t s).term j) - (t s).prediction)
        =O[l] fun s => a s ^ R := by
  obtain ⟨b, hb⟩ := length_cost ha h.one h.length
  let K := b + 2*R + 3
  filter_upwards [eventually_ge_atTop K, h.variation (3*K+1)] with m hm hv
  apply IsBigO.of_bound (m+86 : ℝ)
  filter_upwards [hb, h.second, h.moment m (6*K), h.moment m (4*m), extra_power ha hv,
      ha.pos, ha.zero.eventually_le_const (by norm_num : (0:ℝ) < (1/100)^2)]
    with s hl h₂ h₁ h₀ he hs hu
  have hs' := Real.sqrt_pos.mpr hs
  have hu' := Real.sqrt_le_iff.mpr ⟨by norm_num, hu⟩
  have hv' : (t s).variation m ≤ (√(a s))^(6*K) := by
    rwa [show 6*K = 2*(3*K) by omega, pow_mul, sq_sqrt hs.le]
  have hm' (d : ℕ) (hd : (t s).moment m (√(a s))⁻¹ d * a s ≤ 1) :
      (t s).moment m (√(a s))⁻¹ d ≤ ((√(a s))⁻¹)^2 := by
    rwa [inv_pow, sq_sqrt hs.le, ← one_div (a s), le_div_iff₀ hs]
  have ht := Table.polynomial (R := 2*R) h₂ hs' hu' hl (le_refl K) (hm.trans (Nat.le_succ _))
    hv' (hm' _ h₁) (hm' _ h₀)
  rw [pow_mul, sq_sqrt hs.le] at ht
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hs.le _)]
  exact ht

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ι → E} {w : ι → ℝ} {M : ℕ} {p : ι → FormalMultilinearSeries ℝ E ℝ}

/-- The moving word meets the stationary terminal prediction to every
prescribed power. The coefficient identification is directional and
fixed-degree. No series at the stationary base point is needed. -/
theorem stationary (h : Window l (Meet.scale y w M) t B C) (hy : Meet.Small l y w)
    (hw : ∀ᶠ s in l, 0 < w s) (hM : 0 < M)
    (hp : ∀ j, ∀ᶠ s in l, Meet.term p j y s = (t s).term j) (R : ℕ) :
    ∀ᶠ m in atTop, (fun s => Meet.jet p m y s - (t s).prediction)
      =O[l] fun s => Meet.scale y w M s ^ R := by
  filter_upwards [h.bound (hy.positive hw hM) R] with m hm
  refine hm.congr' ?_ EventuallyEq.rfl
  filter_upwards [(eventually_all_finset (range (m+1))).mpr fun j _ => hp j] with s hs
  rw [Meet.jet_eq_sum, sum_congr rfl hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
