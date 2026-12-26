module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Law

/-! The posterior mass at the step after the last live step. The child of a binary cell can
lose up to twice the unnormalized mass of its parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open MeasureTheory Finset
open Report

variable {K : ℕ} {V Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : Protocol V K} {q : V → Ω → ℝ} {pass : I → Record K → Ω → ℝ}
  {g : ℕ → Record K → Ω → ℝ} (h : Keeping P q pass g) (hq : Regular q μ)

include hq in
theorem cond_mass {k : ℕ} (hk : k ≤ K) (ξ : Record K) (Φ : Record K → Ω → ℝ) :
    P.cond q μ k Φ ξ * P.mass q μ k ξ =
      (∑ η ∈ block k ξ, ∫ ω, Φ η ω * P.like q K η ω ∂μ) / #(block k ξ) := by
  rw [P.cond_eq,P.sum_mass hq hk,← div_div,div_mul_cancel₀ _ (P.mass_pos hq k ξ).ne']

include hq in
theorem cond_child {Φ : Record K → Ω → ℝ} (hΦ : ∀ ξ ω, 0 ≤ Φ ξ ω) (i : Fin K)
    (ξ : Record K) : P.cond q μ (i.val+1) Φ ξ * P.mass q μ (i.val+1) ξ ≤
      2 * (P.cond q μ i.val Φ ξ * P.mass q μ i.val ξ) := by
  rw [cond_mass hq i.isLt,cond_mass hq i.isLt.le,← card_block_succ i ξ,← mul_div_assoc,
    mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine sum_le_sum_of_subset_of_nonneg (fun η hη =>
    mem_block.mpr ((mem_block.mp hη).mono (Nat.le_succ _))) fun η _ _ => ?_
  exact integral_nonneg fun ω => mul_nonneg (hΦ _ _) (P.like_pos hq K η ω).le

include hq in
theorem mass_bounds {i : Fin K} {ξ : Record K} (hsmall : P.gain i ξ ≤ 1/4) :
    3/4 * P.mass q μ i.val ξ ≤ P.mass q μ (i.val+1) ξ ∧
    P.mass q μ (i.val+1) ξ ≤ 5/4 * P.mass q μ i.val ξ := by
  have hs (ω : Ω) : |P.gain i ξ * sign (ξ i) * q (P.site i) ω| ≤ 1/4 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (P.nonneg i ξ)]
    have h₁ : |sign (ξ i)| = 1 := by rcases sign_eq (ξ i) with h | h <;> simp [h]
    rw [h₁,mul_one]
    exact (mul_le_of_le_one_right (P.nonneg i ξ) (hq.bound _ _)).trans hsmall
  rw [Protocol.mass,Protocol.mass,← integral_const_mul,← integral_const_mul]
  constructor
  · refine integral_mono ((P.integrable_like hq i.val ξ).const_mul _) (P.integrable_like hq _ ξ) fun ω => ?_
    rw [P.like_succ i,mul_comm (3/4:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hs ω)).1]) (P.like_pos hq _ _ _).le
  · refine integral_mono (P.integrable_like hq _ ξ) ((P.integrable_like hq i.val ξ).const_mul _) fun ω => ?_
    rw [P.like_succ i,mul_comm (5/4:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hs ω)).2]) (P.like_pos hq _ _ _).le

/-- A margin at the start of the step also protects the posterior after the step. -/
theorem protected_step {i : Fin K} {ξ : Record K} (hsmall : P.gain i ξ ≤ 1/4)
    (hπ : 7/8 ≤ P.cond q μ i.val (g K) ξ) :
    1/2 ≤ P.cond q μ (i.val+1) (g K) ξ ∧ |(h.walk hq).drift i ξ| ≤ 1/2 := by
  let a := P.mass q μ i.val ξ
  let b := P.mass q μ (i.val+1) ξ
  let m := (h.walk hq).mass i.val ξ
  let m' := (h.walk hq).mass (i.val+1) ξ
  have hi := indicator_integrable (μ := μ) (h.indicator K) (h.measurable K)
  have hlo : b - m' ≤ 2 * (a - m) := by
    have h₀ := cond_child (P := P) hq (Φ := fun ξ ω => 1 - g K ξ ω)
      (fun ξ ω => sub_nonneg.mpr (indicator_mem (h.indicator K) ξ ω).2) i ξ
    rw [P.cond_sub hq (fun _ => integrable_const 1) hi,P.cond_sub hq (fun _ => integrable_const 1) hi,
      P.cond_const hq,P.cond_const hq,sub_mul,sub_mul,one_mul,one_mul] at h₀
    rw [show m = _ from walk_mass h hq i.isLt.le ξ,show m' = _ from walk_mass h hq i.isLt ξ]
    exact h₀
  have hu (k) : P.cond q μ k (g K) ξ ≤ 1 :=
    P.cond_le hq hi fun ξ ω => (indicator_mem (h.indicator K) ξ ω).2
  have ha : 0 < a := P.mass_pos hq _ _
  have hb : 0 < b := P.mass_pos hq _ _
  have hm : m ≤ a := (walk_mass h hq i.isLt.le ξ).le.trans (mul_le_of_le_one_left ha.le (hu _))
  have hm' : m' ≤ b := (walk_mass h hq i.isLt ξ).le.trans (mul_le_of_le_one_left hb.le (hu _))
  have hl : 7/8 * a ≤ m := (mul_le_mul_of_nonneg_right hπ ha.le).trans_eq (walk_mass h hq i.isLt.le ξ).symm
  have h₁ : 3/4 * a ≤ b ∧ b ≤ 5/4 * a := mass_bounds hq hsmall
  constructor
  · apply le_of_mul_le_mul_right _ hb
    change _ ≤ P.cond q μ (i.val+1) (g K) ξ * P.mass q μ (i.val+1) ξ
    rw [← walk_mass h hq i.isLt]
    change 1/2 * b ≤ m'
    linarith
  · have hm0 : 0 < m := by linarith
    have h₂ : m' = m * (1 + sign (ξ i) * (h.walk hq).drift i ξ) :=
      (h.walk hq).mass_succ i hm0.ne'
    apply abs_le.mpr
    rcases sign_eq (ξ i) with h₃ | h₃ <;> rw [h₃] at h₂ <;> constructor <;>
      apply le_of_mul_le_mul_left _ hm0 <;> linarith

/-- The ratio of the wider mass to the mass of the kept event is uniformly bounded. -/
theorem wide_one {k : ℕ} (hk : k ≤ K) {ξ : Record K} (hπ : 1/2 ≤ P.cond q μ k (g K) ξ) :
    (h.walk hq).wide k ξ (fun _ => 1) ≤ 2 := by
  rw [Keeping.walk,Protocol.walk_wide _ _ _ _ _ _ _ hk aestronglyMeasurable_const
    (fun _ => (abs_one).le)]
  simp only [mul_one,min_eq_left hk]
  rw [div_le_iff₀ (by linarith : 0 < P.cond q μ k (g K) ξ)]
  refine (P.cond_le hq (indicator_integrable (h.indicator k) (h.measurable k)) fun ξ ω =>
    (indicator_mem (h.indicator k) ξ ω).2).trans ?_
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
