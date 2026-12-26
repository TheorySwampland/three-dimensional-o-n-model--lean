module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Exterior
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Pairing
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Charge

/-! The predictable cost of the additional signal controls both its second moment and the
sum of the squares of its first absolute moments. See positive/change.md (1), (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open MeasureTheory Finset Report Ladder
open Low (upTo upTo_of_lt upTo_of_ge)

variable {K : ℕ} {V Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : Protocol V K} {q : V → Ω → ℝ} {pass : I → Record K → Ω → ℝ}
  {g : ℕ → Record K → Ω → ℝ} (h : Keeping P q pass g) (hq : Regular q μ)

omit [MeasurableSpace Ω] in
theorem known_shift (P : Protocol V K) (q : V → Ω → ℝ) (G : Record K → Ω → ℝ)
    (i : Fin K) : Known i.val (P.keepDrift q G i) := by
  intro ξ ξ' h
  funext ω
  simp only [Protocol.keepDrift,block_congr h,P.adapted i ξ ξ' h]

omit [IsProbabilityMeasure μ] in
include h hq in
theorem tame_shift (i : Fin K) (ξ : Record K) :
    Walk.Tame μ (P.keepDrift q (g K) i ξ) :=
  ⟨P.keepDrift_measurable hq (fun η => (h.measurable K η).aestronglyMeasurable) i ξ,2,
    P.keepDrift_bound hq (fun η ω => (indicator_mem (h.indicator K) η ω).1) i ξ⟩

theorem paid {i : Fin K} {ξ : Record K} (hπ : 1/2 ≤ P.cond q μ i.val (g K) ξ) :
    (h.walk hq).mean i.val ξ (fun ω => P.keepDrift q (g K) i ξ ω ^ 2) ≤
      2 * charge P q μ (g K) i ξ := by
  have hc : P.cond q μ i.val (fun η ω => g K η ω * P.keepDrift q (g K) i ξ ω ^ 2) ξ =
      charge P q μ (g K) i ξ :=
    P.cond_congr fun η hη ω => by rw [known_shift P q (g K) i ξ η (mem_block.mp hη)]
  rw [keep_mean h hq _ _ (tame_shift h hq i ξ).sq,Protocol.kept,hc,
    div_le_iff₀ (by linarith : 0 < P.cond q μ i.val (g K) ξ)]
  nlinarith [charge_nonneg h hq i ξ]

variable (S : Low.Stop (h.walk hq)) {δ : ℝ} {ξ : Record K}

omit [IsProbabilityMeasure μ] in
theorem charge_sum {G : Record K → Ω → ℝ} (hδ : 0 ≤ δ) {τ : ℕ}
    (he : ∀ i < τ, Exterior P q μ G δ i ξ) :
    ∑ i : Fin K with i.val < τ, charge P q μ G i ξ ≤ δ := by
  rcases τ with _ | τ
  · simpa using hδ
  · simpa only [Nat.lt_succ_iff] using (he τ (Nat.lt_succ_self τ)).2

/-- The sum of the extra second moments over all live steps. -/
theorem energy_bound (hδ : 0 ≤ δ)
    (he : ∀ i < S.time ξ, Exterior P q μ (g K) δ i ξ) :
    ∑ i : Fin K with i.val < S.time ξ,
      (h.walk hq).mean i.val ξ (fun ω => P.keepDrift q (g K) i ξ ω ^ 2) ≤ 2 * δ := by
  refine (sum_le_sum fun i hi => paid h hq (i := i) (ξ := ξ)
    (by linarith [(he i.val (mem_filter.mp hi).2).1])).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (charge_sum hδ he) zero_le_two

theorem shift_bound (hδ : 0 ≤ δ)
    (he : ∀ i < S.time ξ, Exterior P q μ (g K) δ i ξ) :
    ∑ i, S.shiftSize (P.keepDrift q (g K)) i ξ ^ 2 ≤ 2 * δ := by
  refine le_trans ?_ (energy_bound h hq S hδ he)
  rw [sum_filter]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i.val < S.time ξ
  · rw [Low.Stop.shiftSize,upTo_of_lt hi,ite_eq_left hi]
    exact (h.walk hq).mean_abs_sq_le (tame_shift h hq i ξ) (S.mass_ne hi.le)
  · rw [Low.Stop.shiftSize,upTo_of_ge hi,ite_eq_right hi]
    norm_num

/-- The first absolute moment of the whole signal on the active steps. -/
theorem push_bound (hδ : 0 ≤ δ)
    (he : ∀ i < S.time ξ, Exterior P q μ (g K) δ i ξ) {r : ℝ}
    (hg : ∀ i, P.gain i ξ ≤ r) :
    ∑ i, upTo (S.time ξ) i ((h.walk hq).push i ξ) ^ 2 ≤ 2 * (K * r^2 + 2 * δ) := by
  have h₁ (i : Fin K) :
      upTo (S.time ξ) i ((h.walk hq).push i ξ) ^ 2 ≤
        2 * (r^2 + S.shiftSize (P.keepDrift q (g K)) i ξ ^ 2) := by
    by_cases hi : i.val < S.time ξ
    swap
    · rw [upTo_of_ge hi,zero_pow (by decide : 2 ≠ 0)]
      positivity
    let T := h.walk hq
    let v := P.keepDrift q (g K) i ξ
    have h₂ : T.mean i.val ξ (fun ω => r * 1 + |v ω|) =
        r + T.mean i.val ξ (fun ω => |v ω|) := by
      rw [T.mean_add ((Walk.Tame.const r).mul (Walk.Tame.const 1)) (tame_shift h hq i ξ).abs,
        T.mean_scale,Walk.mean_one (S.mass_ne hi.le),mul_one]
    have h₃ : T.push i ξ ≤ r + T.mean i.val ξ (fun ω => |v ω|) := by
      rw [← h₂]
      apply T.mean_mono (T.tame_signal i ξ).abs
        (((Walk.Tame.const r).mul (Walk.Tame.const 1)).add (tame_shift h hq i ξ).abs)
      intro ω
      change |P.keptSignal q (g K) i ξ ω| ≤ r * 1 + |v ω|
      rw [P.keptSignal_eq,mul_one]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul,abs_of_nonneg (P.nonneg i ξ)]
      exact (mul_le_of_le_one_right (P.nonneg i ξ) (hq.bound _ _)).trans (hg i)
    have h₄ : 0 ≤ T.push i ξ := T.mean_nonneg fun _ => abs_nonneg _
    rw [upTo_of_lt hi,Low.Stop.shiftSize,upTo_of_lt hi]
    exact (pow_le_pow_left₀ h₄ h₃ 2).trans (by
      change _ ≤ 2 * (r^2 + (T.mean i.val ξ fun ω => |v ω|)^2)
      nlinarith [sq_nonneg (r - T.mean i.val ξ fun ω => |v ω|)])
  refine (sum_le_sum fun i _ => h₁ i).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (shift_bound h hq S hδ he)) zero_le_two

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
