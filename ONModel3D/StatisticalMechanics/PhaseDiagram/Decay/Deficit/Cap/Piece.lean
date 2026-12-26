module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Low

/-! A common matrix and a loss estimate on one set of times. The two estimates
use the same rules for changing the center and for restricting the positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset MeasureTheory Report Schatten

theorem mark_pos {V Ω : Type} [MeasurableSpace Ω] {K : ℕ} {P : Protocol V K}
    {q : V → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hr : Regular q μ)
    {f : Record K → Ω → ℝ} (hf : ∀ ξ ω, 0 ≤ f ξ ω) (k : ℕ) (ξ ω) :
    0 ≤ P.mark q μ k f ξ ω :=
  div_nonneg (sum_nonneg fun η _ => mul_nonneg (hf η ω) (P.like_pos hr K η ω).le)
    (P.sum_mass_pos hr k ξ).le

namespace Trial

variable {N : ℕ+} {S : Finset Site} {K r : ℕ} (T : Trial N S K r)
    {n : Type} [Fintype n] [DecidableEq n] {ξ : Record K} {s : Finset ℕ}
    {X : ℕ → n → SpinConfiguration N → ℝ} {c : ℝ}

/-- Current second moments in the indicated positions. -/
def Current (ξ : Record K) (s : Finset ℕ) (X : ℕ → n → SpinConfiguration N → ℝ) (c : ℝ) : Prop :=
  ∃ C : Matrix n n ℝ, C.PosSemidef ∧ Schatten.norm (7/2) C ≤ c^2 ∧
    ∀ k ∈ s, Below (T.gramAt k ξ (X k)) C

/-- Accumulated unnormalized loss in the indicated positions. -/
def Cost (ξ : Record K) (s : Finset ℕ) (X : ℕ → n → SpinConfiguration N → ℝ) (c : ℝ) : Prop :=
  Schatten.norm (7/2) (∑ k ∈ s, T.lostAt k ξ (X k)) ≤ c^2

/-- Weight in a current second moment. -/
abbrev liveWeight (ξ : Record K) (s : Finset ℕ) (t : ↥s) :=
  T.P.mark T.q T.μ t.val T.ζ ξ

/-- Weight in a loss. -/
abbrev lostWeight (ξ : Record K) (s : Finset ℕ) (t : ↥s) :=
  T.P.mark T.q T.μ (t.val+1) (loss T.g t.val) ξ

theorem live_weight (ξ : Record K) (s : Finset ℕ) : Weight T.μ (T.liveWeight ξ s) :=
  ⟨fun _ => mark_integrable T.reg _ T.ζint ξ,fun _ => mark_pos T.reg T.ζpos _ ξ⟩

theorem lost_weight (ξ : Record K) (s : Finset ℕ) : Weight T.μ (T.lostWeight ξ s) :=
  ⟨fun t => mark_integrable T.reg _ (T.loss_int t) ξ,fun t => mark_pos T.reg (T.loss_pos t) _ ξ⟩

def single {s : Finset ℕ} (U : Finset ↥s) : Prop := ∃ i, U = {i}

theorem current_iff (hc : 0 ≤ c) (hx : ∀ k ∈ s, ∀ i, Ladder.Walk.Tame T.μ (X k i)) :
    T.Current ξ s X c ↔ Tube T.μ (T.liveWeight ξ s) single (fun t => X t.val) c := by
  have h (t : ↥s) : T.gramAt t ξ (X t) = moment T.μ (T.liveWeight ξ s t) (X t) :=
    frame_mark T.reg T.ζint (hx t t.2)
  constructor
  · rintro ⟨C,hC,h₁,h₂⟩
    refine ⟨hc,fun t => hx _ t.2,C,hC,h₁,?_⟩
    rintro U ⟨i,rfl⟩
    rw [sum_singleton,← h]
    exact h₂ i i.2
  rintro ⟨_,_,C,hC,h₁,h₂⟩
  refine ⟨C,hC,h₁,fun k hk => ?_⟩
  have h₃ := h₂ {⟨k,hk⟩} ⟨_,rfl⟩
  rw [sum_singleton,← h] at h₃
  exact h₃

theorem cost_iff (hc : 0 ≤ c) (hx : ∀ k ∈ s, ∀ i, Ladder.Walk.Tame T.μ (X k i)) :
    T.Cost ξ s X c ↔ Tube T.μ (T.lostWeight ξ s) (· = univ) (fun t => X t.val) c := by
  let Z (t : ↥s) := moment T.μ (T.lostWeight ξ s t) (X t)
  have h (t : ↥s) : T.lostAt t ξ (X t) = Z t :=
    frame_mark T.reg (T.loss_int t) (hx t t.2)
  have hi := T.lost_weight ξ s
  have hz : (∑ t, Z t).PosSemidef :=
    Matrix.posSemidef_sum _ fun t _ => moment_pos (hi.int t) (hi.pos t) (hx t t.2)
  have e : ∑ k ∈ s, T.lostAt k ξ (X k) = ∑ t, Z t := by
    rw [← sum_coe_sort s (fun k => T.lostAt k ξ (X k))]
    exact sum_congr rfl fun t _ => h t
  rw [Cost,e]
  constructor
  · exact fun hn => ⟨hc,fun t => hx _ t.2,_,hz,hn,fun U hu => by rw [hu]; exact Below.refl _⟩
  rintro ⟨_,_,C,_,h₁,h₂⟩
  exact (norm_mono (by norm_num) hz (h₂ _ rfl)).trans h₁

omit [DecidableEq n] in
theorem static_cost (k : ℕ) {X : n → SpinConfiguration N → ℝ} (hX : ∀ i, Ladder.Walk.Tame T.μ (X i))
    (ξ : Record K) : Below (T.lostAt k ξ X) ((8:ℝ) • T.gramAt k ξ X) := by
  have h₁ := child_le (P := T.P) T.reg (T.loss_int k) (T.loss_pos k) hX k ξ
  have h₂ : Below (frame T.P T.q T.μ (loss T.g k) k ξ X) ((2:ℝ) • T.gramAt k ξ X) := by
    unfold gramAt
    rw [← frame_smul]
    have hi (η) : Integrable (T.g k η) T.μ :=
      indicator_integrable (T.keep.indicator _) (T.keep.measurable _) _
    refine (frame_le T.reg (T.loss_int k) hi (fun η ω =>
      sub_le_self _ (indicator_mem (T.keep.indicator (k+1)) η ω).1) hX k ξ).trans ?_
    have h₃ : ∀ η ω, 0 ≤ T.P.ahead T.q k T.ζ η ω :=
      fun _ ω => Screen.ahead_nonneg T.reg fun η => T.ζpos η ω
    have hi' (η) : Integrable (T.P.ahead T.q k T.ζ η) T.μ := Integrable.of_bound
      (Screen.ahead_measurable T.reg (fun η => (T.ζint η).aestronglyMeasurable) k η) 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (h₃ η ω)]
        exact Screen.ahead_le_one T.reg fun z => (indicator_mem T.indicator z ω).2)
    have h₄ : Match T.P T.q k (fun η ω => 2 * T.P.ahead T.q k T.ζ η ω)
        (fun η ω => 2 * T.ζ η ω) := by
      intro η ω
      simp only [mul_assoc,← mul_sum,Screen.ahead_mul_sum T.reg]
    rw [← h₄.frame_eq T.reg (fun η => (hi' η).const_mul _) (fun η => (T.ζint η).const_mul _) hX ξ]
    exact frame_le T.reg hi (fun η => (hi' η).const_mul _) (T.keep.compare () k) hX _ _
  refine h₁.trans ?_
  have h₃ := h₂.smul (show (0:ℝ) ≤ 4 by norm_num)
  rwa [smul_smul,show (4:ℝ)*2 = 8 by norm_num] at h₃

theorem current_bound {k : ℕ} {Z : n → SpinConfiguration N → ℝ}
    (hZ : ∀ i, Ladder.Walk.Tame T.μ (Z i)) (hc : 0 ≤ c)
    (h : T.Current ξ {k} (fun _ => Z) c) :
    Schatten.norm (7/2) (T.gramAt k ξ Z) ^ (1/2 : ℝ) ≤ c := by
  obtain ⟨C,_,h₁,h₂⟩ := h
  rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
  exact ⟨hc,(norm_mono (by norm_num) (frame_pos T.reg T.ζint T.ζpos hZ _ _)
    (h₂ k (mem_singleton_self k))).trans h₁⟩

theorem single_bound {k : ℕ} {Z : n → SpinConfiguration N → ℝ}
    (hZ : ∀ i, Ladder.Walk.Tame T.μ (Z i))
    (h : Schatten.norm (7/2) (T.gramAt k ξ Z) ^ (1/2 : ℝ) ≤ c) :
    T.Current ξ {k} (fun _ => Z) c := by
  rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff] at h
  refine ⟨_,frame_pos T.reg T.ζint T.ζpos hZ k ξ,h.2,?_⟩
  rintro k' hk'
  rw [mem_singleton.mp hk']
  exact Below.refl _

theorem current_mono (h : T.Current ξ s X c) {d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) :
    T.Current ξ s X d := by
  obtain ⟨C,hC,h₁,h₂⟩ := h
  exact ⟨C,hC,h₁.trans (pow_le_pow_left₀ hc hcd 2),h₂⟩

theorem cost_mono (h : T.Cost ξ s X c) {d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) :
    T.Cost ξ s X d := le_trans h (pow_le_pow_left₀ hc hcd 2)

end Trial

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
