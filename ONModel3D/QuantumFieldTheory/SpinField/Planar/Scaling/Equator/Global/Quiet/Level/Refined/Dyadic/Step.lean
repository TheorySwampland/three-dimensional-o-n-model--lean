module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single initial spacing can be chosen to avoid the support
radii at all sufficiently fine dyadic levels. The excluded intervals
have summable total length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dyadic

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {R t s : ℝ} {n k : ℕ}

def step (t : ℝ) (n : ℕ) := t / 2^n

theorem pos (ht : 0 < t) (n : ℕ) : 0 < step t n := by unfold step; positivity

theorem half (t : ℝ) (n : ℕ) : step t (n+1) = step t n / 2 := by
  rw [step,step,pow_succ,div_div]

theorem tends (ht : 0 < t) : Tendsto (step t) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => pos ht n⟩
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

private def window (R : ℝ) (n k : ℕ) : Set ℝ :=
  Ioo (R*2^n/k - 16/(2^n)^3) (R*2^n/k + 16/(2^n)^3)

private def steps (R : ℝ) (n : ℕ) := Finset.range (⌊(R+1)*2^n⌋₊+1)
private def bad (R : ℝ) (n : ℕ) := ⋃ k ∈ steps R n, window R n k

private theorem bad_measure (hR : 0 < R) (n : ℕ) :
    volume (bad R n) ≤ ENNReal.ofReal ((R+2)*32*(1/4)^n) := by
  have he (k : ℕ) : volume (window R n k) = ENNReal.ofReal (32/(2^n)^3) := by
    rw [window,Real.volume_Ioo]
    congr 1
    ring
  have hl : ((steps R n).card:ℝ) ≤ (R+2)*2^n := by
    rw [steps,Finset.card_range,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (by positivity : 0 ≤ (R+1)*2^n),
      one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ)) (n := n)]
  refine (measure_biUnion_finset_le (μ := volume) (steps R n) (window R n)).trans ?_
  simp only [he,Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast]
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq ?_)
  rw [show (1:ℝ)/4 = 1/2^2 by norm_num,div_pow,one_pow,← pow_mul (2:ℝ) 2 n,mul_comm 2 n,pow_mul]
  field_simp

private theorem eventually_good (hR : 0 < R) :
    ∀ᵐ t : ℝ, ∀ᶠ n in atTop, t ∉ bad R n := by
  have hs : Summable fun n : ℕ => (R+2)*32*(1/4:ℝ)^n :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/4) (by norm_num)).mul_left _
  exact ae_eventually_notMem
    (ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum (bad_measure hR)))

private theorem bad_of_near (ht : t ∈ Ioo (1:ℝ) 2) (ha : step t n < 1)
    (hk : 0 < k) (h : |R-k*step t n| < (step t n)^4) : t ∈ bad R n := by
  have ht' := zero_lt_one.trans ht.1
  have ha' := pos ht' n
  have hf : (step t n)^4 < 1 := pow_lt_one₀ ha'.le ha (by decide)
  have hx := abs_lt.mp (h.trans hf)
  have hi : k ∈ steps R n := by
    have h₁ : (k:ℝ)*step t n < R+1 := by linarith only [hx.1]
    have h₂ : (k:ℝ) ≤ (R+1)*2^n := by
      rw [step,← mul_div_assoc] at h₁
      exact (le_mul_of_one_le_right (Nat.cast_nonneg k) ht.1.le).trans
        ((div_lt_iff₀ (by positivity)).mp h₁).le
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h₂))
  have hp : 0 < (2:ℝ)^n := by positivity
  have hd : |R*2^n - k*t| < 16/(2^n)^3 := by
    have hb : (step t n)^4 < (2/2^n:ℝ)^4 :=
      pow_lt_pow_left₀ ((div_lt_div_iff_of_pos_right hp).mpr ht.2) ha'.le (by decide)
    have h₁ := mul_lt_mul_of_pos_right (h.trans hb) hp
    rw [← abs_of_pos hp,← abs_mul] at h₁
    rw [abs_of_pos hp,sub_mul,step,mul_assoc,div_mul_cancel₀ _ hp.ne'] at h₁
    refine h₁.trans_eq ?_
    field_simp
    norm_num
  have he : |R*2^n/k - t| < 16/(2^n)^3 := by
    have hv : 0 < (k:ℝ) := by exact_mod_cast hk
    rw [div_sub' hv.ne',abs_div,abs_of_pos hv,div_lt_iff₀ hv]
    exact hd.trans_le (le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ k from hk)))
  exact mem_iUnion₂.mpr ⟨k,hi,by
    rw [window,mem_Ioo]
    constructor <;> linarith only [abs_lt.mp he]⟩

theorem clear (hR : 0 < R) :
    ∀ᵐ t : ℝ, t ∈ Ioo (1:ℝ) 2 → ∀ᶠ n in atTop,
      ∀ k : ℕ, 0 < k → (step t n)^4 ≤ |R-k*step t n| := by
  filter_upwards [eventually_good hR] with t h ht
  have ht' := zero_lt_one.trans ht.1
  filter_upwards [h,(tends ht').eventually
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))] with n hn ha k hk
  exact le_of_not_gt fun he => hn (bad_of_near ht ha hk he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dyadic
