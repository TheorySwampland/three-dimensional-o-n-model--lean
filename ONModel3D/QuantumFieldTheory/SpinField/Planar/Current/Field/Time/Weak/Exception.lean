module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Tile
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A deterministic exception chosen from a mean over ordinary starting points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak

open StatisticalMechanics Finset

variable {t : ℕ} {D : Finset Site} {A H U K R f b : ℝ}
    {T L Y G : Site → ℝ}

/-- Discard only sites where the average price seen from a uniform
starting point exceeds the prescribed multiple of f b. -/
def exceptional (D : Finset Site) (Y : Site → ℝ) (R f b : ℝ) :=
  D.filter (fun i => R*f*b*D.card < Y i)

theorem exceptional_subset (D : Finset Site) (Y : Site → ℝ) (R f b : ℝ) :
    exceptional D Y R f b ⊆ D :=
  filter_subset ..

theorem exceptional_card (hR : 0 < R) (hf : 0 < f) (hb : 0 < b) (hn : 0 < (D.card:ℝ))
    (hy : ∀ i, 0 ≤ Y i)
    (hmean : ∑ i ∈ D, Y i ≤ A*f*(D.card:ℝ)*(t:ℝ)^3*b) :
    ((exceptional D Y R f b).card:ℝ) ≤ A*(t:ℝ)^3 / R := by
  let E := exceptional D Y R f b
  have hh : (∑ _i ∈ E, R*f*b*D.card) ≤ ∑ i ∈ D, Y i := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (exceptional_subset D Y R f b) (fun i _ _ => hy i))
    exact sum_le_sum fun i hi => (mem_filter.mp hi).2.le
  rw [sum_const,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ (by positivity : 0 < R*f*b*D.card)
  exact (hh.trans hmean).trans_eq (by field_simp)

theorem exceptional_sum (hR : 1 ≤ R) (hf : 0 < f) (hb : 0 < b) (hn : 0 < (D.card:ℝ))
    (hvol : (D.card:ℝ) ≤ 343*(t:ℝ)^3)
    (hu : 0 < U) (hk : 0 ≤ K) (hh : 0 ≤ H)
    (hg : ∀ i, 0 ≤ G i) (hl : ∀ i, 0 ≤ L i)
    (hzero : ∑ i ∈ D, L i ≤ H*(t:ℝ)^3*b * ∑ i ∈ D, G i)
    (hp : ∀ i ∈ D, (D.card:ℝ) * (U * T i) ≤ K * (f * L i + G i * Y i)) :
    (∑ i ∈ D \ exceptional D Y R f b, T i) ≤
      K*(H+343) * R * f * ((t:ℝ)^3*b) / U * ((∑ i ∈ D, G i) / D.card) := by
  let E := exceptional D Y R f b
  have hz : 0 ≤ R := zero_le_one.trans hR
  have hg' : 0 ≤ ∑ i ∈ D, G i := sum_nonneg fun i _ => hg i
  have hv : R*f*b*D.card ≤ 343 * (R*f*((t:ℝ)^3*b)) :=
    (mul_le_mul_of_nonneg_left hvol (by positivity : 0 ≤ R*f*b)).trans_eq (by ring)
  have hs : (D.card:ℝ) * (U * ∑ i ∈ D \ E, T i) ≤
      K * ∑ i ∈ D, (f * L i + G i * (343*(R*f*((t:ℝ)^3*b)))) := by
    rw [mul_sum, mul_sum, mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show D \ E ⊆ D from sdiff_subset) (fun i _ _ => mul_nonneg hk
        (add_nonneg (mul_nonneg hf.le (hl i)) (mul_nonneg (hg i) (by positivity)))))
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hi,he⟩ := mem_sdiff.mp hi
    have hi' : Y i ≤ R*f*b*D.card :=
      le_of_not_gt fun h => he (mem_filter.mpr ⟨hi,h⟩)
    exact (hp i hi).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hi'.trans hv) (hg i))) hk)
  rw [sum_add_distrib,← mul_sum,← sum_mul] at hs
  have hw := hzero.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity : 0 ≤ H*(t:ℝ)^3*b) hR) hg')
  apply le_of_mul_le_mul_left _ hn
  apply le_of_mul_le_mul_left _ hu
  rw [mul_left_comm U]
  refine hs.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hw hf.le) le_rfl) hk).trans_eq ?_)
  field_simp

/-- An intermediate ordinary endpoint transfers the two whole-cell
estimates to a bound away from a deterministic exceptional set. -/
theorem select {Z V : Site → Site → ℝ}
    (hR : 1 ≤ R) (hf : 0 < f) (hb : 0 < b) (hn : 0 < (D.card:ℝ))
    (hvol : (D.card:ℝ) ≤ 343*(t:ℝ)^3)
    (hu : 0 < U) (hk : 0 ≤ K) (hh : 0 ≤ H)
    (hg : ∀ i, 0 ≤ G i) (hz : ∀ i j, 0 ≤ Z i j) (hv : ∀ i j, 0 ≤ V i j)
    (hmean : (∑ i ∈ D, ∑ j ∈ D, V i j) ≤ A*f*(D.card:ℝ)*(t:ℝ)^3*b)
    (hzero : (∑ i ∈ D, ∑ j ∈ D, Z i j) ≤ H*(t:ℝ)^3*b * ∑ i ∈ D, G i)
    (hp : ∀ i ∈ D, ∀ j ∈ D, U*T i ≤ K * (f * Z i j + G i * V i j)) :
    ∃ E ⊆ D, (E.card:ℝ) ≤ A*(t:ℝ)^3 / R ∧
      (∑ i ∈ D \ E, T i) ≤ K*(H+343)*R*f*((t:ℝ)^3*b)/U * ((∑ i ∈ D, G i)/D.card) := by
  let Y := fun i => ∑ j ∈ D, V i j
  refine ⟨exceptional D Y R f b, exceptional_subset ..,
    exceptional_card (zero_lt_one.trans_le hR) hf hb hn
      (fun i => sum_nonneg fun j _ => hv i j) hmean,?_⟩
  refine exceptional_sum hR hf hb hn hvol hu hk hh hg
    (L := fun i => ∑ j ∈ D, Z i j) (fun i => sum_nonneg fun j _ => hz i j) hzero ?_
  intro i hi
  have hs := sum_le_sum (hp i hi)
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at hs
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
end
