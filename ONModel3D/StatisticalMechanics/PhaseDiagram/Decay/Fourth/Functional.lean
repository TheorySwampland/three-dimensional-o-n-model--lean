module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Average

/-! Existence of the averages of summable/average.md along an ultrafilter of
upper ends, and the Cauchy inequality used in summable/double.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open Filter Finset
open scoped Topology

variable {d s t a b : ℕ → ℝ} {Λ : (ℕ → ℝ) →ₗ[ℝ] ℝ}

/-- The bounded sequences controlled by `d`. -/
def mildSpace (d : ℕ → ℝ) : Submodule ℝ (ℕ → ℝ) where
  carrier := {s | Mild d s}
  add_mem' hs ht := hs.add ht
  zero_mem' := ⟨0,by simp,by simp⟩
  smul_mem' c _ hs := hs.smul c

/-- The average up to the scale `n`. -/
def average (d s : ℕ → ℝ) (n : ℕ) : ℝ := (∑ k ∈ range n, s k) / ∑ k ∈ range n, d k

theorem average_add (s t : ℕ → ℝ) (n : ℕ) :
    average d (s+t) n = average d s n + average d t n := by
  simp only [average,Pi.add_apply,sum_add_distrib,add_div]

theorem average_smul (c : ℝ) (s : ℕ → ℝ) (n : ℕ) :
    average d (c • s) n = c * average d s n := by
  simp only [average,Pi.smul_apply,smul_eq_mul,← mul_sum,mul_div_assoc]

theorem exists_limit (hd : Divergent d) (hs : Mild d s) :
    ∃ x, Tendsto (average d s) (hyperfilter ℕ) (𝓝 x) := by
  obtain ⟨C,_,h⟩ := hs
  have hb : ∀ᶠ n in atTop, average d s n ∈ Set.Icc (-C) C := by
    filter_upwards [h,hd.diverges.eventually_gt_atTop 0] with n hn h0
    rw [Set.mem_Icc,← abs_le,average,abs_div,abs_of_pos h0,div_le_iff₀ h0]
    exact (abs_sum_le_sum_abs _ _).trans hn
  have hm : Set.Icc (-C) C ∈ (hyperfilter ℕ).map (average d s) :=
    Nat.hyperfilter_le_atTop hb
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds _ (le_principal_iff.mpr hm)
  exact ⟨x,hx⟩

/-- The limit on the controlled sequences. -/
def limit (hd : Divergent d) : mildSpace d →ₗ[ℝ] ℝ where
  toFun s := (exists_limit hd s.2).choose
  map_add' s t := by
    refine tendsto_nhds_unique (exists_limit hd (s+t).2).choose_spec ?_
    refine ((exists_limit hd s.2).choose_spec.add (exists_limit hd t.2).choose_spec).congr ?_
    exact fun n => (average_add _ _ n).symm
  map_smul' c s := by
    refine tendsto_nhds_unique (exists_limit hd (c•s).2).choose_spec ?_
    exact ((exists_limit hd s.2).choose_spec.const_mul c).congr fun n => (average_smul c _ n).symm

theorem average_negligible (hd : Divergent d) {C : ℝ} (h : ∀ n, |∑ k ∈ range n, s k| ≤ C) :
    Tendsto (average d s) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_) (hd.diverges.const_div_atTop C)
  rw [average,Real.norm_eq_abs,abs_div,abs_of_nonneg (sum_nonneg fun k _ => hd.nonneg k)]
  exact div_le_div_of_nonneg_right (h n) (sum_nonneg fun k _ => hd.nonneg k)

theorem exists_average (hd : Divergent d) : ∃ Λ : (ℕ → ℝ) →ₗ[ℝ] ℝ, IsAverage d Λ := by
  obtain ⟨Λ,hΛ⟩ := (limit hd).exists_extend
  have hv {s : ℕ → ℝ} (hs : Mild d s) : Tendsto (average d s) (hyperfilter ℕ) (𝓝 (Λ s)) := by
    have h : Λ s = limit hd ⟨s,hs⟩ := congrArg (fun f => f ⟨s,hs⟩) hΛ
    rw [h]
    exact (exists_limit hd hs).choose_spec
  have hz {s : ℕ → ℝ} (hs : Mild d s) {C : ℝ} (h : ∀ n, |∑ k ∈ range n, s k| ≤ C) :
      Λ s = 0 :=
    tendsto_nhds_unique (hv hs) ((average_negligible hd h).mono_left Nat.hyperfilter_le_atTop)
  have hq {s : ℕ → ℝ} (hs : Summable fun k => |s k|) : Λ s = 0 :=
    hz (.of_summable hd hs) fun n => (abs_sum_le_sum_abs _ _).trans
      (hs.sum_le_tsum _ fun _ _ => abs_nonneg _)
  refine ⟨Λ,?_,?_,?_,fun s => hq⟩
  · intro s hs hp
    obtain ⟨m,hm⟩ := eventually_atTop.mp hp
    let u : ℕ → ℝ := fun k => if k < m then 0 else s k
    let v : ℕ → ℝ := fun k => if k < m then s k else 0
    have hu : Mild d u := hs.mono fun k => by simp only [u]; split_ifs <;> simp
    have hw : Λ v = 0 := hq (summable_of_ne_finset_zero (s := range m) fun k hk => by
      rw [mem_range] at hk; simp only [v,hk,ite_false,abs_zero])
    have he : s = u + v := funext fun k => by simp only [u,v,Pi.add_apply]; split_ifs <;> simp
    rw [he,map_add,hw,add_zero]
    refine ge_of_tendsto' (hv hu) fun n => div_nonneg (sum_nonneg fun k _ => ?_)
      (sum_nonneg fun k _ => hd.nonneg k)
    simp only [u]
    split_ifs with h
    · exact le_rfl
    · exact hm k (not_lt.mp h)
  · refine tendsto_nhds_unique (hv (.self hd)) ((tendsto_const_nhds (x := (1:ℝ))).congr' ?_)
    exact Nat.hyperfilter_le_atTop ((hd.diverges.eventually_gt_atTop 0).mono fun n hn =>
      (div_self hn.ne').symm)
  · intro s hs
    have h1 : Mild d ((fun k => s (k+1)) - s) := by
      rw [sub_eq_add_neg,← neg_one_smul ℝ s]
      exact (hs.later hd).add (hs.smul (-1))
    obtain ⟨C,hC,_⟩ := hs
    refine sub_eq_zero.mp ((map_sub Λ _ _).symm.trans (hz h1 (C := C + C) fun n => ?_))
    simp only [Pi.sub_apply]
    rw [sum_range_sub]
    exact (abs_sub _ _).trans (add_le_add (hC _) (hC _))

namespace IsAverage

theorem congr (hΛ : IsAverage d Λ) (h : ∀ᶠ k in atTop, s k = t k) : Λ s = Λ t := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  refine sub_eq_zero.mp ((map_sub Λ s t).symm.trans (hΛ.summable _
    (summable_of_ne_finset_zero (s := range m) fun k hk => ?_)))
  rw [mem_range,not_lt] at hk
  rw [Pi.sub_apply,hm k hk,sub_self,abs_zero]

theorem mono (hΛ : IsAverage d Λ) (hs : Mild d s) (ht : Mild d t)
    (h : ∀ᶠ k in atTop, s k ≤ t k) : Λ s ≤ Λ t := by
  have := hΛ.nonneg (t - s) (by rw [sub_eq_add_neg,← neg_one_smul ℝ s]; exact ht.add (hs.smul (-1)))
    (h.mono fun k hk => sub_nonneg.mpr hk)
  rwa [map_sub,sub_nonneg] at this

theorem shiftN (hΛ : IsAverage d Λ) (hd : Divergent d) (hs : Mild d s) (m : ℕ) :
    Λ (fun k => s (k+m)) = Λ s := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih,← hΛ.shift _ (hs.laterN hd m)]
    exact congrArg Λ (funext fun k => by rw [add_right_comm,add_assoc])

theorem back (hΛ : IsAverage d Λ) (hd : Divergent d) (hs : Mild d s) (m : ℕ) :
    Λ (fun k => s (k-m)) = Λ s := by
  rw [← hΛ.shiftN hd (hs.earlier hd m) m]
  simp only [Nat.add_sub_cancel]

/-- A sequence small against a controlled one has average zero. -/
theorem small (hΛ : IsAverage d Λ) (hd : Divergent d) (ht : Mild d t)
    (h : ∀ ε > 0, ∀ᶠ k in atTop, |s k| ≤ ε * |t k|) : Λ s = 0 := by
  have ha : Mild d fun k => |t k| := ht.mono fun k => (abs_abs _).le
  have hs : Mild d s := .of_eventually hd ht ((h 1 one_pos).mono fun k hk => by rwa [one_mul] at hk)
  have hb {u : ℕ → ℝ} (hu : Mild d u) (h : ∀ ε > 0, ∀ᶠ k in atTop, |u k| ≤ ε * |t k|)
      (ε : ℝ) (hε : 0 < ε) : Λ u ≤ ε * Λ fun k => |t k| := by
    have := hΛ.mono hu (ha.smul ε) ((h ε hε).mono fun k hk => (le_abs_self _).trans hk)
    rwa [map_smul,smul_eq_mul] at this
  have hz {u : ℕ → ℝ} (hu : Mild d u) (h : ∀ ε > 0, ∀ᶠ k in atTop, |u k| ≤ ε * |t k|) :
      Λ u ≤ 0 := by
    have hT := hΛ.nonneg _ ha (.of_forall fun k => abs_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := hb hu h (ε / (1 + Λ fun k => |t k|)) (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at this
    rw [zero_add]
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_le_mul_of_nonneg_right hc.le hT]
  refine le_antisymm (hz hs h) ?_
  have := hz (hs.smul (-1)) fun ε hε => (h ε hε).mono fun k hk => by
    simpa only [Pi.smul_apply,smul_eq_mul,neg_one_mul,abs_neg] using hk
  rw [map_smul,smul_eq_mul,neg_one_mul] at this
  linarith

/-- The Cauchy inequality for averages. -/
theorem cauchy (hΛ : IsAverage d Λ) (hs : Mild d s) (ha : Mild d a) (hb : Mild d b)
    (pa : ∀ k, 0 ≤ a k) (pb : ∀ k, 0 ≤ b k)
    (h : ∀ᶠ k in atTop, |s k| ≤ Real.sqrt (a k) * Real.sqrt (b k)) :
    |Λ s| ≤ Real.sqrt (Λ a) * Real.sqrt (Λ b) := by
  have hA := hΛ.nonneg a ha (.of_forall pa)
  have hB := hΛ.nonneg b hb (.of_forall pb)
  have key {u : ℕ → ℝ} (hu : Mild d u)
      (h : ∀ᶠ k in atTop, |u k| ≤ Real.sqrt (a k) * Real.sqrt (b k)) (t : ℝ) (ht : 0 < t) :
      2 * Λ u ≤ t * Λ a + t⁻¹ * Λ b := by
    have := hΛ.mono (hu.smul 2) ((ha.smul t).add (hb.smul t⁻¹)) (h.mono fun k hk => by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      have h1 := two_mul_le_add_sq (Real.sqrt (t * a k)) (Real.sqrt (t⁻¹ * b k))
      rw [Real.sq_sqrt (mul_nonneg ht.le (pa k)),Real.sq_sqrt (mul_nonneg (inv_pos.mpr ht).le (pb k)),
        mul_assoc,← Real.sqrt_mul (mul_nonneg ht.le (pa k)),
        show t * a k * (t⁻¹ * b k) = a k * b k by field_simp,Real.sqrt_mul (pa k)] at h1
      linarith [le_abs_self (u k)])
    simpa only [map_add,map_smul,smul_eq_mul] using this
  have hk (t : ℝ) (ht : 0 < t) : 2 * |Λ s| ≤ t * Λ a + t⁻¹ * Λ b := by
    rcases abs_cases (Λ s) with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e]
    · exact key hs h t ht
    · have := key (hs.smul (-1)) (h.mono fun k hk => by
        simpa only [Pi.smul_apply,smul_eq_mul,neg_one_mul,abs_neg] using hk) t ht
      simpa only [map_smul,smul_eq_mul,neg_one_mul] using this
  have hq (t : ℝ) : 0 ≤ Λ a * (t*t) + (-(2 * |Λ s|)) * t + Λ b := by
    rcases lt_or_ge 0 t with ht | ht
    · have := mul_le_mul_of_nonneg_right (hk t ht) ht.le
      rw [add_mul,mul_right_comm t⁻¹,inv_mul_cancel₀ ht.ne',one_mul] at this
      linarith
    · have := mul_nonneg hA (mul_self_nonneg t)
      have := mul_nonneg (abs_nonneg (Λ s)) (neg_nonneg.mpr ht)
      linarith
  have hd := discrim_le_zero hq
  rw [← Real.sqrt_mul hA,← abs_abs (Λ s),← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by unfold discrim at hd; linarith)

end IsAverage

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
