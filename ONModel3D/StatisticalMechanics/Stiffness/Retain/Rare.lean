module

public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Stuck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Separated boxes rarely all contain a site with a low height. In half of the
boxes some path has a small product of amplitudes, or in half of the boxes all
heights are small, which contradicts the mean of the heights, road.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open MeasureTheory
open Color
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open Frozen (IsSignal rows meanSum)
open Scalar (cells Separated)
open scoped Classical

variable {A : Type*} [MeasurableSpace A] {P : Measure A} [IsProbabilityMeasure P]
  {a : A → Site → ℝ} {B β h C K : ℝ} {r : ℕ} {T S : Finset Site}

theorem meanSum_eq (β s : ℝ) (a : Site → ℝ) (U : Finset Site) (h : ℝ) :
    meanSum β s a U h = ∑ x ∈ U, height β s a x - U.card * h := by
  have hi (x : Site) : Integrable (fun ω => a x * ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.sign (ω x) - h)
      (Frozen.law β s a).toMeasure :=
    ((integrable_law β s a (Frozen.continuous_sign x)).const_mul _).sub (integrable_const _)
  rw [meanSum]
  simp only [Frozen.excess]
  rw [integral_finsetSum _ fun x _ => hi x, ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_sub ((integrable_law β s a (Frozen.continuous_sign x)).const_mul _)
    (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
  rfl

/-- All heights in many separated boxes are rarely below half of the mean. -/
theorem small_le (hs : IsSignal P a β 0 h C) (hβ : 0 ≤ β) (hh : 0 < h) (hC : 0 < C) (hK : 0 < K)
    (hr : 1 ≤ r) (hT : Separated r T)
    (he : ∀ x ∈ cells r T, ∑ y ∈ cells r T, (1 + dist x y)⁻¹ ≤ K * (r:ℝ) ^ 2) :
    P.real {ω | ∀ x ∈ cells r T, height β 0 (a ω) x ≤ h / 2} ≤
      Real.exp (-(h ^ 2 / (16 * C * K) * T.card * r)) := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  have hU : (cells r T).Nonempty := by
    obtain ⟨c, hc⟩ := hne
    exact ⟨c, Scalar.center_mem_cells r hc⟩
  have hR := Frozen.rows_pos hU
  set n : ℝ := ((cells r T).card : ℝ) with hn
  set R := rows (cells r T)
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast hU.card_pos
  have hm := hs.mean_le hβ (cells r T) (t := h * n / (4 * C * R)) (by positivity)
  have hrow : R ≤ n * (K * (r:ℝ) ^ 2) := by
    refine (Finset.sum_le_card_nsmul _ _ _ he).trans_eq (nsmul_eq_mul _ _)
  have hcard : (T.card : ℝ) * r ^ 3 ≤ n := by
    rw [hn, Scalar.cells_card hT]
    push_cast
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 3)
      (Nat.cast_nonneg _)
    linarith only [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  refine le_trans ?_ (hm.trans (Real.exp_le_exp.mpr ?_))
  · have hmeas : MeasurableSet {ω | meanSum β 0 (a ω) (cells r T) h ≤
        -((cells r T).card * (h/2))} := measurableSet_le (hs.measurable_law hβ
      (fun τ => Finset.measurable_sum _ fun x _ => ((hs.measurable x).mul_const _).sub_const _)
      fun ω => Frozen.continuous_excess _ _ _) measurable_const
    have hint : (∫ ω, (if meanSum β 0 (a ω) (cells r T) h ≤ -((cells r T).card * (h/2))
        then (1:ℝ) else 0) ∂P) = P.real {ω | meanSum β 0 (a ω) (cells r T) h ≤
          -((cells r T).card * (h/2))} := by
      rw [← integral_indicator_one hmeas]
      rfl
    rw [hint]
    refine measureReal_mono (fun ω hω => ?_) (measure_ne_top P _)
    change meanSum β 0 (a ω) (cells r T) h ≤ _
    rw [meanSum_eq]
    have := Finset.sum_le_card_nsmul _ _ _ (Set.mem_ofPred_eq.mp hω)
    rw [nsmul_eq_mul] at this
    linarith only [this]
  · have h1 : -(h * n / (4*C*R) * (n * (h/2))) + C * (h * n / (4*C*R)) ^ 2 * R =
        -(h ^ 2 * n ^ 2 / (16 * C * R)) := by field_simp; ring
    rw [h1, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    calc
      _ = h ^ 2 * (T.card * r * R) / K := by field_simp
      _ ≤ h ^ 2 * (T.card * r * (n * (K * (r:ℝ) ^ 2))) / K := by gcongr
      _ = h ^ 2 * ((T.card * r ^ 3) * n) := by field_simp
      _ ≤ h ^ 2 * (n * n) := by gcongr
      _ = _ := by ring

/-- road.md (6) with constants which depend only on the coupling, the mean, the
sub-Gaussian constant, the moment of the amplitudes and the energy of the boxes. -/
theorem exists_rare (hβ : 0 < β) (hh : h ∈ Set.Ioc (0:ℝ) 1) (hC : 0 < C) (hB : 1 ≤ B) (K : ℝ) :
    ∃ (r₀ : ℕ) (M c : ℝ), 1 ≤ r₀ ∧ 0 < M ∧ 0 < c ∧ ∀ {A : Type*} [MeasurableSpace A] (P : Measure A)
      [IsProbabilityMeasure P] (a : A → Site → ℝ), IsSignal P a β 0 h C → HasProduct P a B →
        ∀ r ≥ r₀, ∀ S : Finset Site, Separated r S →
          (∀ x ∈ cells r S, ∑ y ∈ cells r S, (1 + dist x y)⁻¹ ≤ K * (r:ℝ) ^ 2) →
            P.real {ω | ∀ z ∈ S, ∃ x ∈ move z (box r), height β 0 (a ω) x < Real.exp (-(M * r))} ≤
              3 * Real.exp (-(c * S.card * r)) := by
  have ht := tanh_pos hβ
  let L := Real.log B
  have hL : 0 ≤ L := Real.log_nonneg hB
  let D := 2 * (16 + 7 * L)
  let l := Real.log (Real.tanh β)⁻¹
  have hl : 0 < l := Real.log_pos (one_lt_inv₀ ht |>.mpr (Real.tanh_lt_one β))
  let M := 2 * D + 6 * l + Real.log (2 / h)
  have hh2 : 0 < Real.log (2 / h) := Real.log_pos ((one_lt_div hh.1).mpr (by linarith only [hh.2]))
  let K' := max K 1
  have hK' : 0 < K' := lt_max_of_lt_right one_pos
  let c := min (h ^ 2 / (32 * C * K')) 2
  have hc : 0 < c := lt_min (by have := hh.1; positivity) two_pos
  refine ⟨max 1 ⌈2 * Real.log 2 / c⌉₊, M, c / 2, le_max_left _ _, by positivity, half_pos hc, ?_⟩
  intro A _ P _ a hs hp r hr S hS he
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr1' : (1:ℝ) ≤ r := by exact_mod_cast hr1
  have hrc : 2 * Real.log 2 ≤ c * r := by
    rw [mul_comm c, ← div_le_iff₀ hc]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hr)
  let q := Real.exp (-(D * r))
  have hq : 0 < q := Real.exp_pos _
  let F := S.powerset.filter fun T => S.card ≤ 2 * T.card
  let X (T : Finset Site) : Set A := {ω | ∀ c ∈ T, Stuck (a ω) r q c}
  let Y (T : Finset Site) : Set A := {ω | ∀ x ∈ cells r T, height β 0 (a ω) x ≤ h / 2}
  have hF {T : Finset Site} (h : T ∈ F) : T ⊆ S ∧ (S.card : ℝ) ≤ 2 * T.card := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    exact ⟨Finset.mem_powerset.mp h1, by exact_mod_cast h2⟩
  have hsub : {ω | ∀ z ∈ S, ∃ x ∈ move z (box r), height β 0 (a ω) x < Real.exp (-(M * r))} ⊆
      ⋃ T ∈ F, X T ∪ Y T := by
    intro ω hω
    let T₁ := S.filter (Stuck (a ω) r q)
    let T₂ := S.filter fun z => ¬ Stuck (a ω) r q z
    have hT : T₁.card + T₂.card = S.card := Finset.card_filter_add_card_filter_not _
    simp only [Set.mem_iUnion]
    by_cases h1 : S.card ≤ 2 * T₁.card
    · exact ⟨T₁, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), h1⟩,
        .inl fun z hz => (Finset.mem_filter.mp hz).2⟩
    · refine ⟨T₂, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        by omega⟩, .inr fun v hv => ?_⟩
      obtain ⟨z, hz, hv⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨hz, hn⟩ := Finset.mem_filter.mp hz
      obtain ⟨u, hu, hlow⟩ := hω z hz
      refine (height_of_not_stuck hβ (hs.range ω) hq hn hu hv).trans ?_
      have hκ : Real.tanh β = Real.exp (-l) := by
        rw [← Real.log_inv, inv_inv, Real.exp_log ht]
      have h2 : h / 2 = Real.exp (-Real.log (2 / h)) := by
        rw [← Real.log_inv, inv_div, Real.exp_log (by have := hh.1; positivity)]
      rw [div_le_iff₀ (by positivity), hκ, h2, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
        ← Real.exp_add, ← Real.exp_add]
      refine hlow.le.trans (Real.exp_le_exp.mpr ?_)
      push_cast
      have := mul_le_mul_of_nonneg_left hr1' hh2.le
      simp only [M]
      linarith only [this]
  have hX {T : Finset Site} (hT : T ∈ F) : P.real (X T) ≤ 2 * Real.exp (-(c * S.card * r)) := by
    obtain ⟨h1, h2⟩ := hF hT
    refine (stuck_le hp hB (fun ω x => (hs.range ω x).1) hq
      fun c hc d hd h => hS (h1 hc) (h1 hd) h).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    have hb : (2*(r:ℝ)+1) ^ 6 * (√q * B ^ (6*r+1)) ≤ Real.exp (-(4 * r)) := by
      have e1 : (2*(r:ℝ)+1) ^ 6 ≤ Real.exp (12 * r) := by
        have := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (2*(r:ℝ))) 6
        rwa [← Real.exp_natCast_mul, show ((6:ℕ):ℝ) * (2 * r) = 12 * r by push_cast; ring] at this
      have e2 : √q = Real.exp (-(D * r) / 2) := by
        rw [Real.exp_half]
      have e3 : B ^ (6*r+1) ≤ Real.exp (7 * L * r) := by
        rw [← Real.exp_log (one_pos.trans_le hB), ← Real.exp_natCast_mul]
        refine Real.exp_le_exp.mpr ?_
        push_cast
        have := mul_le_mul_of_nonneg_left hr1' hL
        simp only [L] at this ⊢
        linarith only [this]
      refine (mul_le_mul e1 (mul_le_mul_of_nonneg_left e3 (Real.sqrt_nonneg _)) (by positivity)
        (Real.exp_pos _).le).trans_eq ?_
      rw [e2, ← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [D]
      ring
    refine (pow_le_pow_left₀ (by positivity) hb _).trans ?_
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have h3 : c * S.card * r ≤ 2 * (2 * T.card) * r := by
      gcongr
      exact min_le_right _ _
    linarith only [h3]
  have hY {T : Finset Site} (hT : T ∈ F) : P.real (Y T) ≤ Real.exp (-(c * S.card * r)) := by
    obtain ⟨h1, h2⟩ := hF hT
    have hsub := Scalar.cells_mono r h1
    refine (small_le hs hβ.le hh.1 hC hK' hr1 (fun c hc d hd h => hS (h1 hc) (h1 hd) h)
      fun x hx => ?_).trans (Real.exp_le_exp.mpr ?_)
    · refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        inv_nonneg.mpr (by positivity)).trans ((he x (hsub hx)).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · rw [neg_le_neg_iff]
      calc
        _ ≤ h ^ 2 / (32 * C * K') * (2 * T.card) * r := by
          gcongr
          exact min_le_left _ _
        _ = _ := by ring
  refine (measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (3 * Real.exp (-(c * S.card * r))) fun T hT =>
      (measureReal_union_le _ _).trans ?_).trans ?_))
  · linarith only [hX hT, hY hT]
  · have hcard : (F.card : ℝ) ≤ Real.exp (S.card * Real.log 2) := by
      rw [Real.exp_natCast_mul, Real.exp_log two_pos]
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_powerset S)
    rw [nsmul_eq_mul, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hcard
      (Real.exp_pos _).le).trans ?_) (by norm_num)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hrc (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)
    linarith only [this]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
