module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.History
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Pass from a single ordinary history to the charge history at the same integer radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak

open MeasureTheory NonGaussian
open NonGaussian.Qualification (amplitude amplitude_pos amplitude_antitone)
open NonGaussian.Threshold (boxSum_pos boxSum_mono boxSum_scale free_at_chi)
open NonGaussian.Long.Range (weight weight_le_iff regular_iff_weight regular_log)
open NonGaussian.Budget (dyadicLog IsRecord record_zero)
open Critical (slidingConstant slidingConstant_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t r : ℕ} {C ρ p A : ℝ}

/-- Once the charge history is bounded at a radius, the same
absolute envelope also controls every larger radius. -/
theorem weight_after (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hc : 1 ≤ C)
    (ht : 1 ≤ t) (hu : t ≤ r) (hh : Charge.Regular (amplitude ν) (-ρ) C t) :
    NonGaussian.Long.Range.weight (amplitude ν) ρ r ≤ C * amplitude ν t := by
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  apply (weight_le_iff (ht.trans hu)).mpr
  intro a ha har
  rcases le_total a t with h|h
  · have he := (weight_le_iff ht).mp ((regular_iff_weight ht).mp hh) a ha h
    exact le_trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left
        (Nat.cast_nonneg _) ht' (Nat.cast_le.mpr hu)) hρ) (amplitude_pos hν _).le) he
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (ht.trans hu)
  exact mul_le_mul
    ((Real.rpow_le_one (by positivity) ((div_le_one hr).mpr (Nat.cast_le.mpr har)) hρ).trans hc)
    (amplitude_antitone hν h) (amplitude_pos hν _).le (zero_le_one.trans hc)

private theorem previous (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p)
    (hA : 0 < A) (ht : 1 ≤ t) (hr : Charge.Regular (boxSum ν) p A t) :
    Charge.Regular (boxSum ν) p (A*(4*slidingConstant)) (2^(Nat.log 2 t)) := by
  let s := 2^(Nat.log 2 t)
  have hs : 0 < s := by unfold s; positivity
  have hst : s ≤ t := Nat.pow_log_le_self _ (by omega)
  have hh : t < s*2 := by
    unfold s
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hX : boxSum ν t ≤ 4*slidingConstant * boxSum ν s := by
    have hv := (div_le_iff₀ (by positivity)).mp (boxSum_scale hν hs hst)
    have hh' : (t:ℝ) ≤ s*2 := by exact_mod_cast hh.le
    have he := pow_le_pow_left₀ ht'.le hh' 2
    have hk := boxSum_pos hν s
    have hg := slidingConstant_pos
    refine hv.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_)
    field_simp
    norm_num
  change Charge.Regular (boxSum ν) p (A*(4*slidingConstant)) s
  intro a ha has
  refine (hr a ha (has.trans hst)).trans ?_
  have he := Real.rpow_le_rpow (by positivity : 0 ≤ (a:ℝ)/t)
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hs' (Nat.cast_le.mpr hst)) hp
  exact (mul_le_mul (mul_le_mul_of_nonneg_left he hA.le) hX
    (boxSum_pos hν t).le (by positivity)).trans_eq (by ring)

/-- A single superlinear history, even with a multiplicative
constant, is enough. An exact record at a slightly smaller slope
lies a bounded number of dyadic steps back. -/
theorem history (hν : IsFreeBoundaryState betaChi ν) (hp : 1 < p) (hA : 0 < A)
    (hρ : 0 ≤ ρ) (hr : ρ < 3) (hg : 4-p < ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℕ, 1 ≤ t → Charge.Regular (boxSum ν) p A t →
      Charge.Regular (amplitude ν) (-ρ) C t := by
  let q := (p+max 1 (4-ρ))/2
  have hq : 1 < q := by unfold q; linarith only [hp,le_max_left 1 (4-ρ)]
  have hq' : q < p := by
    have he : max 1 (4-ρ) < p := max_lt hp (by linarith only [hg])
    unfold q
    linarith only [he]
  have hgap : 4-q < ρ := by unfold q; linarith only [hg,le_max_right (1:ℝ) (4-ρ)]
  let M := A*(4*slidingConstant)
  have hm := slidingConstant_pos
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (Real.logb 2 M / (p-q))
  obtain ⟨F,hF,h⟩ := IntegerCharge.Growth.History.regular hν hq hρ hr hgap
  obtain ⟨B,hB,hb⟩ := Scaling.Record.Contact.amplitude_near hν (zero_lt_one.trans_le hF) ρ (L+1)
  refine ⟨max 1 (F*B),le_max_left ..,fun t ht ht' => ?_⟩
  let j := Nat.log 2 t
  obtain ⟨i,_,hi,hi',hij⟩ := (record_zero (dyadicLog (boxSum ν)) q).select (Nat.zero_le j)
  have he : Charge.Regular (boxSum ν) (- -p) M (2^j) := by
    rw [neg_neg]
    exact previous hν (by linarith only [hp]) hA ht ht'
  have hh := regular_log (ρ := -p) (boxSum_pos hν) hM he hi
  have htj : (j:ℝ) ≤ i + (L:ℝ) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hq')
    linarith only [hh,hij,(div_lt_iff₀ (sub_pos.mpr hq')).mp hL]
  have hj : j ≤ i + L := by exact_mod_cast htj
  have hst : 2^i ≤ t :=
    (Nat.pow_le_pow_right (by decide) hi).trans (Nat.pow_log_le_self _ (by omega))
  have hti : t ≤ 2^(j+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hx := h i hi'
  have hv := (hb i (j+1) (by omega) hx).trans
    (mul_le_mul_of_nonneg_left (amplitude_antitone hν hti) hB.le)
  apply (regular_iff_weight ht).mpr
  refine (weight_after hν hρ hF (one_le_pow₀ one_le_two) hst hx).trans ?_
  exact (mul_le_mul_of_nonneg_left hv (zero_le_one.trans hF)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (amplitude_pos hν t).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
