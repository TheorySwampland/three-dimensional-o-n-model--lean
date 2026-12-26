module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Cap
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Keep

/-! Discrete replacement of (8) in slow/cap.md. A test may fail in the very report
in which the weight is lost. Allocate the losses backwards among the records passing
the test, preserving the conditional mean just before each report for every spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open MeasureTheory Finset Report

variable {V Ω I : Type} [MeasurableSpace Ω] {K : ℕ} {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} {pass : I → Record K → Ω → ℝ} {g : ℕ → Record K → Ω → ℝ}

/-- Unnormalized loss during the report numbered `k`. -/
def loss (g : ℕ → Record K → Ω → ℝ) (k : ℕ) (ξ : Record K) (ω : Ω) : ℝ :=
  g k ξ ω - g (k+1) ξ ω

/-- The conditional masses for each spin agree at time `k`. -/
def Match (P : Protocol V K) (q : V → Ω → ℝ) (k : ℕ) (f u : Record K → Ω → ℝ) : Prop :=
  ∀ ξ ω, ∑ η ∈ block k ξ, f η ω * P.like q K η ω =
    ∑ η ∈ block k ξ, u η ω * P.like q K η ω

omit [MeasurableSpace Ω] in
theorem Match.mono {k l : ℕ} {f u : Record K → Ω → ℝ} (h : Match P q l f u) (hkl : k ≤ l) :
    Match P q k f u := fun ξ ω => block_eq_of_block hkl (fun η => h η ω) ξ

theorem allocate_one (hq : Signal q) (hr : Regular q μ) (k : ℕ)
    {u H : Record K → Ω → ℝ} (hu : ∀ ξ, Measurable (u ξ)) (hH : ∀ ξ, Measurable (H ξ))
    (hu₀ : ∀ ξ ω, 0 ≤ u ξ ω) (hH₀ : ∀ ξ ω, 0 ≤ H ξ ω)
    (le : ∀ ξ ω, ∑ η ∈ block k ξ, u η ω * P.like q K η ω ≤
      ∑ η ∈ block k ξ, H η ω * P.like q K η ω) :
    ∃ f, (∀ ξ, Measurable (f ξ)) ∧ (∀ ξ ω, 0 ≤ f ξ ω ∧ f ξ ω ≤ H ξ ω) ∧ Match P q k f u := by
  let B (F : Record K → Ω → ℝ) (ξ : Record K) (ω : Ω) :=
    ∑ η ∈ block k ξ, F η ω * P.like q K η ω
  have hb (F : Record K → Ω → ℝ) (hF : ∀ ξ, Measurable (F ξ)) (ξ) : Measurable (B F ξ) :=
    Finset.measurable_fun_sum _ fun η _ => (hF η).mul (Screen.like_measurable hq K η)
  have hu' (ξ ω) : 0 ≤ B u ξ ω :=
    sum_nonneg fun η _ => mul_nonneg (hu₀ η ω) (P.like_pos hr K η ω).le
  let a (ξ : Record K) (ω : Ω) := B u ξ ω / B H ξ ω
  refine ⟨fun ξ ω => a ξ ω * H ξ ω,fun ξ => ((hb _ hu ξ).div (hb _ hH ξ)).mul (hH ξ),
    fun ξ ω => ?_,fun ξ ω => ?_⟩
  · have h : B u ξ ω ≤ B H ξ ω := le ξ ω
    refine ⟨mul_nonneg (div_nonneg (hu' ξ ω) ((hu' ξ ω).trans h)) (hH₀ ξ ω),
      mul_le_of_le_one_left (hH₀ ξ ω) ?_⟩
    rcases ((hu' ξ ω).trans h).eq_or_lt with he | hp
    · simp [a,← he]
    exact (div_le_one hp).mpr h
  · have h₁ (η) (hη : η ∈ block k ξ) : a η ω = a ξ ω := by
      simp only [a,B,block_congr (mem_block.mp hη)]
    calc
      _ = a ξ ω * B H ξ ω := by
        unfold B
        rw [mul_sum]
        exact sum_congr rfl fun η hη => by simp only [h₁ η hη,mul_assoc]
      _ = B u ξ ω := by
        by_cases h : B H ξ ω = 0
        · have h' : B u ξ ω ≤ B H ξ ω := le ξ ω
          rw [h,mul_zero]
          exact le_antisymm (hu' ξ ω) (h'.trans_eq h)
        exact div_mul_cancel₀ _ h

variable (h : Keeping P q pass g) (hq : Signal q) (hr : Regular q μ)

include h hq hr in
theorem allocate_from (b : I) (hp : ∀ ξ, Measurable (pass b ξ)) (hp₀ : ∀ ξ ω, 0 ≤ pass b ξ ω)
    (s : ℕ) (hs : s ≤ K) :
    ∃ f : ℕ → Record K → Ω → ℝ, (∀ k ξ, Measurable (f k ξ)) ∧ (∀ k ξ ω, 0 ≤ f k ξ ω) ∧
      (∀ ξ ω, ∑ k ∈ Ico s K, f k ξ ω ≤ 2 * pass b ξ ω) ∧
      ∀ k ∈ Ico s K, Match P q k (f k) (loss g k) := by
  induction hs using Nat.decreasingInduction with
  | self =>
    refine ⟨fun _ _ _ => 0,fun _ _ => measurable_const,fun _ _ _ => le_rfl,fun ξ ω => ?_,?_⟩
    · simpa using mul_nonneg zero_le_two (hp₀ ξ ω)
    simp
  | of_succ s hs ih =>
    obtain ⟨f,hf,hf₀,hf₁,hf₂⟩ := ih
    let H (ξ : Record K) (ω : Ω) := 2 * pass b ξ ω - ∑ k ∈ Ico (s+1) K, f k ξ ω
    have hH (ξ) : Measurable (H ξ) :=
      ((hp ξ).const_mul 2).sub (Finset.measurable_fun_sum _ fun k _ => hf k ξ)
    have hL (ξ ω) : 0 ≤ loss g s ξ ω := sub_nonneg.mpr (h.anti _ _ ξ ω s.le_succ)
    have hle (ξ ω) : ∑ η ∈ block s ξ, loss g s η ω * P.like q K η ω ≤
        ∑ η ∈ block s ξ, H η ω * P.like q K η ω := by
      have h₁ : ∑ η ∈ block s ξ, (∑ k ∈ Ico (s+1) K, f k η ω) * P.like q K η ω =
          ∑ η ∈ block s ξ, (g (s+1) η ω - g K η ω) * P.like q K η ω := by
        have t (η : Record K) : g (s+1) η ω - g K η ω =
            ∑ k ∈ Ico (s+1) K, loss g k η ω := by
          simp only [loss,sum_Ico_eq_sub _ hs,sum_range_sub']
          ring
        simp only [t,sum_mul]
        rw [sum_comm,sum_comm (s := block s ξ)]
        exact sum_congr rfl fun k hk =>
          (hf₂ k hk).mono (s.le_succ.trans (mem_Ico.mp hk).1) ξ ω
      have h₂ : ∑ η ∈ block s ξ, g s η ω * P.like q K η ω ≤
          ∑ η ∈ block s ξ, 2 * pass b η ω * P.like q K η ω := by
        refine (sum_le_sum fun η _ =>
          mul_le_mul_of_nonneg_right (h.compare b s η ω) (P.like_pos hr K η ω).le).trans_eq ?_
        simp only [mul_assoc,← mul_sum,Screen.ahead_mul_sum hr]
      simp only [H,sub_mul,sum_sub_distrib]
      rw [h₁]
      simp only [loss,sub_mul,sum_sub_distrib]
      have h₃ : 0 ≤ ∑ η ∈ block s ξ, g K η ω * P.like q K η ω :=
        sum_nonneg fun η _ => mul_nonneg
          (by rcases h.indicator K η ω with e | e <;> simp [e]) (P.like_pos hr K η ω).le
      linarith
    obtain ⟨y,hy,hy₀,hy₁⟩ := allocate_one hq hr s (u := loss g s) (H := H)
      (fun ξ => (h.measurable s ξ).sub (h.measurable (s+1) ξ)) hH hL
      (fun ξ ω => sub_nonneg.mpr (hf₁ ξ ω)) hle
    refine ⟨fun k => if k = s then y else f k, ?_, ?_, ?_, ?_⟩
    · intro k ξ
      dsimp only
      split_ifs
      · exact hy ξ
      exact hf k ξ
    · intro k ξ ω
      dsimp only
      split_ifs
      · exact (hy₀ ξ ω).1
      exact hf₀ k ξ ω
    · intro ξ ω
      dsimp only
      rw [sum_eq_sum_Ico_succ_bot hs]
      have e (k) (hk : k ∈ Ico (s+1) K) : (if k = s then y else f k) = f k :=
        ite_eq_right (ne_of_gt (mem_Ico.mp hk).1)
      rw [sum_congr rfl (fun k hk => congrFun (congrFun (e k hk) ξ) ω),ite_eq_left rfl]
      have hy' := (hy₀ ξ ω).2
      unfold H at hy'
      linarith
    · intro k hk
      dsimp only
      split_ifs with he
      · subst k
        exact hy₁
      exact hf₂ k (mem_Ico.mpr ⟨lt_of_le_of_ne (mem_Ico.mp hk).1 (Ne.symm he),(mem_Ico.mp hk).2⟩)

include h hq hr in
/-- Each loss can be replaced at the preceding time by an integrable part of one
terminal test. The parts together cost at most twice that test. -/
theorem allocate [IsProbabilityMeasure μ] (b : I) (hp : ∀ ξ, Measurable (pass b ξ))
    (he : ∀ ξ ω, pass b ξ ω = 0 ∨ pass b ξ ω = 1) :
    ∃ f : ℕ → Record K → Ω → ℝ, (∀ k < K, ∀ ξ, Integrable (f k ξ) μ) ∧
      (∀ k ξ ω, 0 ≤ f k ξ ω) ∧ (∀ ξ ω, ∑ k ∈ range K, f k ξ ω ≤ 2 * pass b ξ ω) ∧
      ∀ k < K, Match P q k (f k) (loss g k) := by
  have hs (ξ ω) : 0 ≤ pass b ξ ω ∧ pass b ξ ω ≤ 1 := by
    rcases he ξ ω with e | e <;> simp [e]
  obtain ⟨f,hf,hf₀,hf₁,hf₂⟩ := allocate_from h hq hr b hp (fun ξ ω => (hs ξ ω).1) 0 (Nat.zero_le K)
  rw [Nat.Ico_zero_eq_range] at hf₁ hf₂
  refine ⟨f,fun k hk ξ => ?_,hf₀,hf₁,fun k hk => hf₂ k (mem_range.mpr hk)⟩
  refine Integrable.of_bound (hf k ξ).aestronglyMeasurable 2 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (hf₀ k ξ ω)]
  exact (single_le_sum (fun i _ => hf₀ i ξ ω) (mem_range.mpr hk)).trans
    ((hf₁ ξ ω).trans (mul_le_of_le_one_right zero_le_two (hs ξ ω).2))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
