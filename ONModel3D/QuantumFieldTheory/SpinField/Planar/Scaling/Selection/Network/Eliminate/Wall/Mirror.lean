module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall

open Critical MeasureTheory Filter Set Stress.Fixed
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Q : FieldLaw 2} {Δ δ K C u : ℝ}
    {r : ℕ → ℕ} {X : ℕ → Observable} {J B : ℕ}
    {g : space Q Δ →L[ℝ] low Q Δ 21}

/-- A one-mirror witness is required only after choosing the sequence of
mirror positions. An upper bound on a further subsequence suffices. -/
def Reflected (ν : ProbabilityMeasure (SpinConfiguration 2))
    (g : space Q Δ →L[ℝ] low Q Δ 21)
    (r : ℕ → ℕ) (X : ℕ → Observable) (K C : ℝ) : Prop :=
  ∀ (k h : ℕ → ℕ), Tendsto k atTop atTop → ∀ u : ℝ, K < u →
    Tendsto (fun i => (h i : ℝ) / r (k i)) atTop (𝓝 u) →
      ∃ w : space Q Δ, ‖w‖ ≤ C ∧ g w = 0 ∧ ∀ ε > (0 : ℝ), ∃ᶠ i in atTop,
        Shell.mirror ν (X (k i)) (h i) ≤ ‖step Q Δ (K/u) w‖ + ε

variable [FiniteDimensional ℝ (low Q Δ 21)]

private theorem weight (s : Letter.Packet.Field.Radial.System Q Δ)
    (hg : ‖g - (low Q Δ 21).orthogonalProjectionOnto‖ ≤ δ)
    (hK : 0 < K) (hu : K < u) (hu' : u ≤ B) (hδ : (B:ℝ)^21 * δ ≤ 1)
    {w : space Q Δ} (hw : ‖w‖ ≤ C) (hz : g w = 0) :
    u^21 * ‖step Q Δ (K/u) w‖ ≤ (1 + K^21)*C := by
  have hd := (norm_nonneg (g - (low Q Δ 21).orthogonalProjectionOnto)).trans hg
  have hp := hK.trans hu
  have ht : Stress.Insertion.Radial.UnitRadius (K/u) :=
    ⟨div_pos hK hp,(div_le_one hp).mpr hu.le⟩
  have he := decay s (by norm_num) ht hg hz
  rw [show (21:ℝ) = ↑(21:ℕ) by norm_num,Real.rpow_natCast] at he
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg hp.le 21)).trans ?_
  rw [← mul_assoc,mul_add,div_pow,mul_div_cancel₀ _ (pow_pos hp 21).ne']
  exact mul_le_mul (add_le_add ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hp.le hu' 21) hd).trans hδ) le_rfl) hw (norm_nonneg w) (by positivity)

/-- Uniformity on the whole discrete range follows from compactness of
the physical mirror positions. The final constant is independent of B. -/
theorem uniform (s : Letter.Packet.Field.Radial.System Q Δ)
    (hg : ‖g - (low Q Δ 21).orthogonalProjectionOnto‖ ≤ δ)
    (hr : Tendsto r atTop atTop) (hK : 0 < K) (hJ : K < 2*(J:ℝ))
    (hδ : (B:ℝ)^21 * δ ≤ 1) (h : Reflected ν g r X K C) :
    ∀ᶠ n in atTop, ∀ j : ℕ, 2*(J*r n) ≤ j → j ≤ B*r n →
      (j:ℝ)^21 * Shell.mirror ν (X n) j ≤ (r n:ℝ)^21 * ((1+K^21)*C + 1) := by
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

  obtain ⟨w,hw,hz,hh⟩ := h (k ∘ l) (j ∘ l) (hk.comp hl.tendsto_atTop) v hv' ht
  let E := ‖step Q Δ (K/v) w‖
  let ε := (1/2)/v^21
  have hb' : v^21 * (E+ε) < (1+K^21)*C + 1 := by
    rw [mul_add,show v^21 * ε = 1/2 from mul_div_cancel₀ _ (pow_pos hv₀ 21).ne']
    exact add_lt_add_of_le_of_lt (weight s hg hK hv' hv.2 hδ hw hz) (by norm_num)
  have hn' := ((ht.pow 21).mul_const (E+ε)).eventually_lt_const hb'
  obtain ⟨i,hi,hi',hr'⟩ := ((hh ε (by unfold ε; positivity)).and_eventually
    (hn'.and ((hr.comp (hk.comp hl.tendsto_atTop)).eventually_gt_atTop 0))).exists
  have ht' : t (l i)^21 * Shell.mirror ν (X (k (l i))) (j (l i)) < (1+K^21)*C + 1 :=
    (mul_le_mul_of_nonneg_left hi (by unfold t; positivity : 0 ≤ t (l i)^21)).trans_lt hi'
  have hr₀ : 0 < (r (k (l i)) : ℝ) := Nat.cast_pos.mpr hr'
  unfold t at ht'
  rw [div_pow,div_mul_eq_mul_div,div_lt_iff₀' (pow_pos hr₀ 21)] at ht'
  exact (hb (l i)).not_ge ht'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall
end
