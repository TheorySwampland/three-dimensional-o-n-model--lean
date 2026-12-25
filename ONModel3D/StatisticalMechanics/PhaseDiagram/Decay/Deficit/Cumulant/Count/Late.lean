module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Edge
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer.Integral

/-! The cost of a reachable state from the numbers of the labels which are not updated in the
layers, and from the integral of the contractions, which pays for the edges. The proof of theorem B
of research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count

open Finset MeasureTheory

variable {ι : Type} [DecidableEq ι] [Fintype ι] {K : Frame ι} {D : Finset (Finset (Option ι))}
  {J : ℕ}

open scoped Classical in
/-- Every layer adds the labels which are not updated in it. -/
theorem late_sum {ℓ : ℕ → ℕ} (hℓ : ∀ t s, Reach K 0 J (initial D) t s → t < J →
    (∀ C f g, ¬ Close K (t+1) s C f g) → #{i | ¬ State.Free K (t+1) s i} ≤ ℓ (t+1))
    {t : ℕ} {s : State ι} (h : Reach K 0 J (initial D) t s) :
    (∀ i, s.time i ≤ t) ∧ ∑ i, ((t:ℝ) - s.time i) ≤ ∑ j ∈ Icc 1 t, (ℓ j : ℝ) := by
  induction h with
  | start => simp [initial]
  | step _ _ k ih =>
    have e : ∀ {j : ℕ} {s s' : State ι}, Step K j s s' → s'.time = s.time := fun k => by
      cases k <;> rfl
    rw [e k]; exact ih
  | @next t s hs ht hc ih =>
    have h1 := hℓ t s hs ht hc
    refine ⟨fun i => ?_, ?_⟩
    · simp only [State.update]
      split_ifs
      · exact le_rfl
      · exact (ih.1 i).trans (Nat.le_succ t)
    · rw [sum_Icc_succ_top (by omega)]
      have h2 : ∀ i, (((t+1:ℕ):ℝ) - (s.update K (t+1)).time i) ≤
          ((t:ℝ) - s.time i) + if ¬ State.Free K (t+1) s i then 1 else 0 := fun i => by
        have h3 : (s.time i : ℝ) ≤ t := by exact_mod_cast ih.1 i
        simp only [State.update]
        by_cases h4 : State.Free K (t+1) s i
        · simp only [h4, not_true_eq_false, ite_true, ite_false]; push_cast; linarith
        · simp only [h4, not_false_eq_true, ite_true, ite_false]; push_cast; linarith
      refine (sum_le_sum fun i _ => h2 i).trans ?_
      rw [sum_add_distrib, sum_boole]
      exact add_le_add ih.2 (by exact_mod_cast h1)

omit [DecidableEq ι] in
theorem contraction_real_mono (x : ι → Site) :
    Monotone fun w => (Table.Layer.contraction Set.univ (position x) w : ℝ) :=
  fun _ _ h => Nat.cast_le.2 (Table.Layer.contraction_mono _ _ h)

/-- The edges of the layers are paid by the integral of the contractions. -/
theorem edge_cost {M L : ℝ} (hM : 1 < M) (hJ : M ^ J ≤ L) (hK : ∀ l, K.near l = M ^ l)
    (hD : Family D) {t : ℕ} {s : State ι} (h : Reach K 0 J (initial D) t s) :
    ∑ j ∈ Icc 1 J, (s.edge j : ℝ) * Real.log (L / M ^ j) ≤
      ∫ w in (1:ℝ)..L, (Table.Layer.contraction Set.univ (position K.point) w : ℝ) / w := by
  have hM0 : 0 < M := by linarith
  have hL : 1 ≤ L := (one_le_pow₀ hM.le).trans hJ
  have hint : IntervalIntegrable (fun w => (Table.Layer.contraction Set.univ (position K.point) w : ℝ) / w)
      volume 1 L := by
    simp only [div_eq_mul_inv]
    refine (contraction_real_mono K.point).intervalIntegrable.mul_continuousOn ?_
    refine continuousOn_inv₀.mono fun w hw => ?_
    rw [Set.uIcc_of_le hL] at hw
    exact (lt_of_lt_of_le one_pos hw.1).ne'
  have hone (j : ℕ) (hj : j ∈ Icc 1 J) : IntervalIntegrable
      (fun w => (Set.Ici (M ^ j)).indicator (fun _ => (1:ℝ)) w * w⁻¹) volume 1 L ∧
      ∫ w in (1:ℝ)..L, (Set.Ici (M ^ j)).indicator (fun _ => (1:ℝ)) w * w⁻¹ = Real.log (L / M ^ j) := by
    have h1 : 1 ≤ M ^ j := one_le_pow₀ hM.le
    have h2 : M ^ j ≤ L := (pow_le_pow_right₀ hM.le (mem_Icc.1 hj).2).trans hJ
    have hm : Monotone ((Set.Ici (M ^ j)).indicator fun _ : ℝ => (1:ℝ)) := fun a b hab => by
      by_cases ha : a ∈ Set.Ici (M ^ j)
      · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (le_trans ha hab)]
      · rw [Set.indicator_of_notMem ha]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hi (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) : IntervalIntegrable
        (fun w => (Set.Ici (M ^ j)).indicator (fun _ => (1:ℝ)) w * w⁻¹) volume a b := by
      refine hm.intervalIntegrable.mul_continuousOn (continuousOn_inv₀.mono fun w hw => ?_)
      rw [Set.uIcc_of_le hab] at hw
      exact (lt_of_lt_of_le one_pos (ha.trans hw.1)).ne'
    refine ⟨hi 1 L le_rfl hL, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 1 _ le_rfl h1) (hi _ L h1 h2)]
    have e1 : ∫ w in (1:ℝ)..M ^ j, (Set.Ici (M ^ j)).indicator (fun _ => (1:ℝ)) w * w⁻¹ = 0 := by
      rw [intervalIntegral.integral_of_le h1, ← integral_Ioc_eq_integral_Ioo.symm]
      refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
      rw [Set.indicator_of_notMem (not_le.2 hw.2), zero_mul]
    have e2 : ∫ w in (M ^ j)..L, (Set.Ici (M ^ j)).indicator (fun _ => (1:ℝ)) w * w⁻¹ =
        ∫ w in (M ^ j)..L, w⁻¹ := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [Set.uIcc_of_le h2] at hw
      rw [Set.indicator_of_mem (Set.mem_Ici.2 hw.1), one_mul]
    rw [e1, e2, zero_add, integral_inv_of_pos (by positivity) (by linarith)]
  have hsum : IntervalIntegrable (fun w => ∑ j ∈ Icc 1 J, (s.edge j : ℝ) *
      ((Set.Ici (M ^ j)).indicator (fun _ => (1:ℝ)) w * w⁻¹)) volume 1 L := by
    have h := IntervalIntegrable.sum (Icc 1 J) fun j hj =>
      (hone j hj).1.const_mul (s.edge j : ℝ)
    convert h using 1
    funext w
    rw [Finset.sum_apply]
  calc ∑ j ∈ Icc 1 J, (s.edge j : ℝ) * Real.log (L / M ^ j) =
      ∫ w in (1:ℝ)..L, ∑ j ∈ Icc 1 J, (s.edge j : ℝ) *
        ((Set.Ici (M ^ j)).indicator (fun _ => (1:ℝ)) w * w⁻¹) := by
        rw [intervalIntegral.integral_finsetSum fun j hj => (hone j hj).1.const_mul _]
        exact sum_congr rfl fun j hj => by
          rw [intervalIntegral.integral_const_mul, (hone j hj).2]
    _ ≤ _ := by
        refine intervalIntegral.integral_mono_on hL hsum hint fun w hw => ?_
        have hw0 : 0 < w := by linarith [hw.1]
        rw [div_eq_mul_inv]
        simp only [← mul_assoc]
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hw0.le)
        have h1 := edge_le hD h (w := w) ((Icc 1 J).filter fun j => M ^ j ≤ w) fun j hj => by
          rw [hK]; exact (mem_filter.1 hj).2
        rw [sum_filter] at h1
        refine le_trans (le_of_eq ?_) (Nat.cast_le (α := ℝ).2 h1)
        push_cast
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : M ^ j ≤ w
        · rw [Set.indicator_of_mem (Set.mem_Ici.2 hj), ite_eq_left hj, mul_one]
        · rw [Set.indicator_of_notMem (fun h => hj (Set.mem_Ici.1 h)), ite_eq_right hj, mul_zero]

open scoped Classical in
/-- The logarithm of the cost of a reachable state. -/
theorem log_cost_le {M L ρ ε : ℝ} (hM : 1 < M) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hJ : M ^ J ≤ L)
    (hK : ∀ l, K.near l = M ^ l) (hD : Family D) {ℓ : ℕ → ℕ}
    (hℓ : ∀ t s, Reach K 0 J (initial D) t s → t < J →
      (∀ C f g, ¬ Close K (t+1) s C f g) → #{i | ¬ State.Free K (t+1) s i} ≤ ℓ (t+1))
    {t : ℕ} {s : State ι} (h : Reach K 0 J (initial D) t s) :
    Real.log (cost M L ρ ε J t s) ≤ ρ * (Real.log M * ∑ j ∈ Icc 1 J, (ℓ j : ℝ)) +
      ε * ∫ w in (1:ℝ)..L, (Table.Layer.contraction Set.univ (position K.point) w : ℝ) / w := by
  have hM0 : 0 < M := by linarith
  have hL : 1 ≤ L := (one_le_pow₀ hM.le).trans hJ
  have hpos (j : ℕ) : 0 < L / M ^ j := by positivity
  have htJ : t ≤ J := by
    clear hℓ
    induction h with
    | start => exact Nat.zero_le _
    | step _ _ _ ih => exact ih
    | next _ h _ _ => exact h
  rw [cost, Real.log_mul (Real.rpow_pos_of_pos hM0 _).ne'
    (prod_ne_zero_iff.2 fun j _ => (Real.rpow_pos_of_pos (hpos j) _).ne'), Real.log_rpow hM0,
    Real.log_prod fun j _ => (Real.rpow_pos_of_pos (hpos j) _).ne']
  refine add_le_add ?_ ?_
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hρ
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ((late_sum hℓ h).2.trans ?_) (Real.log_nonneg hM.le)
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl htJ) fun _ _ _ => Nat.cast_nonneg _
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (edge_cost hM hJ hK hD h) hε)
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [Real.log_rpow (hpos j), mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count
end
