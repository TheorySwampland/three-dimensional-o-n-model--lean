module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Rate
import Mathlib.Tactic

/-! The backward count cost differs from the forward cost only at the
two boundary nodes. The extra terminal cost times the mesh size vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance

open MeasureTheory Four.Stream Filter Finset

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {b K R : ℝ} {n : ℕ} {ν : Measure (World N V E (2*n))} [IsProbabilityMeasure ν]
    (w : Difference.Window b K R) (G : Graph N V E) (a : E → ℝ)
    (h : Support K R ν) (hn : 0 < n)

include w

theorem charge_nonneg {k : ℕ} (hk : k ≤ 2*n) (hs : Ito.time b n k ∈ Ito.slab b)
    {ω : World N V E (2*n)} (hw : ω ∈ box N V E (2*n) K R) : 0 ≤ charge G a b k ω :=
  sum_nonneg fun i _ => cost_nonneg w G a hs (snapshot_mem hw hk) i

omit [DecidableEq V] [DecidableEq E] [IsProbabilityMeasure ν] in
theorem integral_start_nonneg (h : Support K R ν) :
    0 ≤ ∫ ω, G.gain a (b/2) (now ω n) ∂ν :=
  integral_nonneg_of_ae (h.ae.mono fun _ hw => gain_nonneg w G a
    ⟨le_rfl,(half_lt_self w.hb).le⟩ (snapshot_mem hw (by omega)))

omit [IsProbabilityMeasure ν] in
theorem integral_total_nonneg (h : Support K R ν) (hn : 0 < n) :
    0 ≤ ∫ ω, total G a b ω ∂ν :=
  integral_nonneg_of_ae (h.ae.mono fun _ hw => sum_nonneg fun j hj =>
    charge_nonneg w G a j.isLt.le (Ito.time_mem w.hb hn hj).1 hw)

theorem eventual_bill {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (ν : Measure (World N V E (2*n))) [IsProbabilityMeasure ν],
      Support K R ν →
      Ito.size b n * ((∫ ω, bill G a b false ω ∂ν) + (∫ ω, bill G a b true ω ∂ν)) ≤
        2 * (Ito.size b n * (∫ ω, total G a b ω ∂ν)) + ε := by
  obtain ⟨M,_,hM⟩ := last_bound w G a
  have he := (Ito.size_tendsto b).mul_const M
  rw [zero_mul] at he
  filter_upwards [eventually_gt_atTop 0,he.eventually_lt_const hε] with n hn he' ν _ h
  have hu : (∫ ω, bill G a b true ω ∂ν) ≤ (∫ ω, total G a b ω ∂ν) + M := by
    have hi := integrable_total w G a h hn
    have h₁ := integrable_bill w G a h hn true
    have h₂ := hi.fun_add (integrable_const M)
    have heq : (∫ ω, total G a b ω + M ∂ν) = (∫ ω, total G a b ω ∂ν) + M := by
      rw [integral_add hi (integrable_const M),integral_const,probReal_univ,one_smul]
    refine (integral_mono_ae h₁ h₂ ?_).trans_eq heq
    filter_upwards [h.ae] with ω hw
    rw [bill_true]
    have hs : Ito.time b n n ∈ Ito.slab b := by
      rw [Ito.time_first b hn]
      exact ⟨le_rfl,(half_lt_self w.hb).le⟩
    refine add_le_add le_rfl ((sub_le_self _ (charge_nonneg w G a (by omega) hs hw)).trans ?_)
    unfold charge
    rw [Ito.time_last b hn]
    exact hM _ (snapshot_mem hw le_rfl)
  simp_rw [bill_false]
  linarith only [mul_le_mul_of_nonneg_left hu (Ito.size_pos w.hb hn).le,he']

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance
end
