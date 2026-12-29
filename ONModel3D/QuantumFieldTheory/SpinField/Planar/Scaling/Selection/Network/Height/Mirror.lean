module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Mirror
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! One moving mirror after elimination of a magnetic band. The band
and the power are free, and the mirror may also see a hidden part which
is not magnetic but decays with the same power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height

open Critical MeasureTheory Filter Set Stress.Fixed
open Uniqueness.Rank.Radial.Wall.Read (space)
open Eliminate (low step decay)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Q : FieldLaw 2} {Δ δ K C D q u : ℝ}
    {r : ℕ → ℕ} {X : ℕ → Observable} {J B : ℕ}
    {g : space Q Δ →L[ℝ] low Q Δ q}

/-- The magnetic state is annihilated by the exterior row. The number D
bounds the contribution of all other charges. -/
def Reflected (ν : ProbabilityMeasure (SpinConfiguration 2))
    (g : space Q Δ →L[ℝ] low Q Δ q)
    (r : ℕ → ℕ) (X : ℕ → Observable) (K C D : ℝ) : Prop :=
  ∀ (k h : ℕ → ℕ), Tendsto k atTop atTop → ∀ u : ℝ, K < u →
    Tendsto (fun i => (h i : ℝ) / r (k i)) atTop (𝓝 u) →
      ∃ w : space Q Δ, ‖w‖ ≤ C ∧ g w = 0 ∧ ∀ ε > (0 : ℝ), ∃ᶠ i in atTop,
        Shell.mirror ν (X (k i)) (h i) ≤ ‖step Q Δ (K/u) w‖ + D * (K/u)^q + ε

variable [FiniteDimensional ℝ (low Q Δ q)]

private theorem weight (s : Letter.Packet.Field.Radial.System Q Δ) (hq : 0 ≤ q)
    (hg : ‖g - (low Q Δ q).orthogonalProjectionOnto‖ ≤ δ)
    (hK : 0 < K) (hu : K < u) (hu' : u ≤ B) (hδ : (B:ℝ)^q * δ ≤ 1)
    {w : space Q Δ} (hw : ‖w‖ ≤ C) (hz : g w = 0) :
    u^q * (‖step Q Δ (K/u) w‖ + D * (K/u)^q) ≤ (1 + K^q)*C + K^q*D := by
  have hd := (norm_nonneg (g - (low Q Δ q).orthogonalProjectionOnto)).trans hg
  have hp := hK.trans hu
  have hk := Real.rpow_nonneg hK.le q
  have hv := Real.rpow_nonneg hp.le q
  have ht : Stress.Insertion.Radial.UnitRadius (K/u) :=
    ⟨div_pos hK hp,(div_le_one hp).mpr hu.le⟩
  have he := decay s hq ht hg hz
  have hc : u^q * (K/u)^q = K^q := by
    rw [Real.div_rpow hK.le hp.le,mul_div_cancel₀ _ (Real.rpow_pos_of_pos hp q).ne']
  have h₁ : u^q * ‖step Q Δ (K/u) w‖ ≤ (1 + K^q)*C := by
    refine (mul_le_mul_of_nonneg_left he hv).trans ?_
    rw [← mul_assoc,mul_add,hc]
    exact mul_le_mul (add_le_add ((mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hp.le hu' hq) hd).trans hδ) le_rfl) hw (norm_nonneg w) (by positivity)
  have h₂ : u^q * (D * (K/u)^q) = K^q*D := by rw [mul_left_comm,hc,mul_comm]
  rw [mul_add,h₂]
  exact add_le_add_left h₁ _

/-- Uniformity over all mirrors between two fixed multiples of the wall
follows from compactness. The bound does not depend on the last one. -/
theorem uniform (s : Letter.Packet.Field.Radial.System Q Δ) (hq : 0 ≤ q)
    (hg : ‖g - (low Q Δ q).orthogonalProjectionOnto‖ ≤ δ)
    (hr : Tendsto r atTop atTop) (hK : 0 < K) (hJ : K < 2*(J:ℝ))
    (hδ : (B:ℝ)^q * δ ≤ 1) (h : Reflected ν g r X K C D) :
    ∀ᶠ n in atTop, ∀ j : ℕ, 2*(J*r n) ≤ j → j ≤ B*r n →
      (j:ℝ)^q * Shell.mirror ν (X n) j ≤ (r n:ℝ)^q * ((1+K^q)*C + K^q*D + 1) := by
  by_contra hn
  obtain ⟨k,hk,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  push Not at hbad
  choose j hj hj' hb using hbad
  let t (i : ℕ) := (j i : ℝ) / r (k i)
  have hm : ∀ᶠ i in atTop, t i ∈ Icc (2*(J:ℝ)) B := by
    filter_upwards [(hr.comp hk).eventually_gt_atTop 0] with i hi
    have hr' : 0 < (r (k i):ℝ) := Nat.cast_pos.mpr hi
    refine ⟨(le_div_iff₀ hr').mpr ?_,(div_le_iff₀ hr').mpr ?_⟩
    · rw [mul_assoc]
      exact_mod_cast hj i
    exact_mod_cast hj' i
  obtain ⟨v,hv,l,hl,ht⟩ := isCompact_Icc.tendsto_subseq' hm.frequently
  have hv' := hJ.trans_le hv.1
  have hv₀ := hK.trans hv'
  have hp := Real.rpow_pos_of_pos hv₀ q

  obtain ⟨w,hw,hz,hh⟩ := h (k ∘ l) (j ∘ l) (hk.comp hl.tendsto_atTop) v hv' ht
  let E := ‖step Q Δ (K/v) w‖ + D * (K/v)^q
  let ε := (1/2)/v^q
  have hb' : v^q * (E+ε) < (1+K^q)*C + K^q*D + 1 := by
    rw [mul_add,show v^q * ε = 1/2 from mul_div_cancel₀ _ hp.ne']
    exact add_lt_add_of_le_of_lt (weight s hq hg hK hv' hv.2 hδ hw hz) (by norm_num)
  have hn' := ((ht.rpow_const (p := q) (Or.inl hv₀.ne')).mul_const (E+ε)).eventually_lt_const hb'
  obtain ⟨i,hi,hi',hr'⟩ := ((hh ε (by unfold ε; positivity)).and_eventually
    (hn'.and ((hr.comp (hk.comp hl.tendsto_atTop)).eventually_gt_atTop 0))).exists
  have ht₀ : 0 ≤ t (l i) := by unfold t; positivity
  have ht' : t (l i)^q * Shell.mirror ν (X (k (l i))) (j (l i)) <
      (1+K^q)*C + K^q*D + 1 :=
    (mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg ht₀ q)).trans_lt hi'
  have hr₀ : 0 < (r (k (l i)) : ℝ) := Nat.cast_pos.mpr hr'
  unfold t at ht'
  rw [Real.div_rpow (Nat.cast_nonneg _) hr₀.le,div_mul_eq_mul_div,
    div_lt_iff₀' (Real.rpow_pos_of_pos hr₀ q)] at ht'
  exact (hb (l i)).not_ge ht'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height
end
