module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Side
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform comparison and collapse of the two end-cap readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder

open Filter Set MeasureTheory
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q d M : ℝ} {F G : ℝ → ℂ → Fin 3 → E}

def capPrice (q : ℝ) : ℝ := ∫ z, plateAt q z

theorem capPrice_nonneg (q : ℝ) : 0 ≤ capPrice q :=
  integral_nonneg fun _ => plate.nonneg

theorem pulse_mass_on (hd : 0 < d) : ∫ τ in Ioc 0 (9*d/8), pulse d τ = 1 := by
  refine Eq.trans ?_ (pulse_mass hd)
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro τ hτ
  by_cases h : 0 < τ
  · exact pulse_hi hd (not_le.mp (fun hb => hτ ⟨h,hb⟩)).le
  exact pulse_lo hd ((not_lt.mp h).trans hd.le)

theorem cap_bound (hq : 0 < q) (hd : 0 < d)
    (h : ∀ τ ∈ Icc d (9*d/8), ∀ z : ℂ, ‖z‖ ≤ 5*q → ‖F τ z 2‖ ≤ M) :
    ‖cap q d F‖ ≤ capPrice q * M := by
  have hi : Integrable (plateAt q) :=
    (plateAt_smooth q).continuous.integrable_of_hasCompactSupport (plateAt_compact hq)
  have hm := (pulse_integrable hd).integrableOn (s := Ioc 0 (9*d/8))
  refine (norm_integral_le_of_norm_le (hm.mul_const (capPrice q * M)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    by_cases ht : d ≤ τ
    · rw [norm_smul,Real.norm_of_nonneg (pulse_nonneg hd τ)]
      refine mul_le_mul_of_nonneg_left ?_ (pulse_nonneg hd τ)
      rw [capPrice,← integral_mul_const]
      refine norm_integral_le_of_norm_le (hi.mul_const M) (.of_forall fun z => ?_)
      by_cases hz : ‖z‖ ≤ 5*q
      · have hp : 0 ≤ plateAt q z := plate.nonneg
        rw [norm_smul,Real.norm_of_nonneg hp]
        exact mul_le_mul_of_nonneg_left (h τ ⟨ht,hτ.2⟩ z hz) hp
      · rw [plateAt_zero hq (not_le.mp hz).le,zero_smul,norm_zero,zero_mul]
    · rw [pulse_lo hd (not_le.mp ht).le,zero_smul,norm_zero,zero_mul]
  · rw [integral_mul_const,pulse_mass_on hd,one_mul]

theorem cap_sub (hq : 0 < q) (hd : 0 < d) (hF : Regular q d F) (hG : Regular q d G) :
    cap q d (F - G) = cap q d F - cap q d G := by
  unfold cap
  rw [← integral_sub (hF.cap_integrable hq hd) (hG.cap_integrable hq hd)]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
  simp only [Pi.sub_apply,smul_sub,integral_sub (hF.cap_slice hq hτ) (hG.cap_slice hq hτ)]

theorem cap_sub_bound (hq : 0 < q) (hd : 0 < d) (hF : Regular q d F) (hG : Regular q d G)
    (h : ∀ τ ∈ Icc d (9*d/8), ∀ z : ℂ, ‖z‖ ≤ 5*q → ‖F τ z 2 - G τ z 2‖ ≤ M) :
    ‖cap q d F - cap q d G‖ ≤ capPrice q * M := by
  rw [← cap_sub hq hd hF hG]
  exact cap_bound hq hd h

variable [CompleteSpace E]

theorem cap_constant (q : ℝ) (hd : 0 < d) (f : ℂ → E) :
    cap q d (fun _ z _ => f z) = ∫ z, plateAt q z • f z := by
  rw [cap,integral_smul_const,pulse_mass_on hd,one_smul]

theorem cap_limit (hq : 0 < q) (hF : Regular q d F) (hd : 0 < d)
    {f : ℂ → E} (hf : Continuous f)
    (hu : TendstoUniformlyOn (fun τ z => F τ z 2) f (𝓝[>] 0) (Metric.closedBall 0 (5*q))) :
    Tendsto (fun r => cap q r F) (𝓝[>] 0) (𝓝 (∫ z, plateAt q z • f z)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < capPrice q + 1 := by linarith [capPrice_nonneg q]
  let η := ε / (capPrice q + 1)
  have hη : 0 < η := div_pos hε hp
  obtain ⟨δ,hδ,hub⟩ := Metric.mem_nhdsWithin_iff.mp ((Metric.tendstoUniformlyOn_iff.mp hu) η hη)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity : 0 < δ/2))] with r hr hrd hrδ
  have hr' : 0 < r := hr
  have hFr : Regular q r F := fun τ hτ ht => hF τ hτ (by linarith)
  have hG : Regular q r (fun _ z (_ : Fin 3) => f z) :=
    fun _ _ _ _ _ _ => (hf.comp continuous_snd).continuousAt
  rw [dist_eq_norm,← cap_constant q hr' f]
  refine (cap_sub_bound hq hr' hFr hG (M := η) ?_).trans_lt ?_
  · intro τ hτ z hz
    have ht : 0 < τ := hr'.trans_le hτ.1
    have hτδ : τ ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball,dist_zero_right,Real.norm_of_nonneg ht.le]
      have hrd' : r < δ/2 := hrδ
      linarith [hτ.2]
    rw [← dist_eq_norm,dist_comm]
    exact (hub (show τ ∈ Metric.ball (0:ℝ) δ ∩ Ioi 0 from ⟨hτδ,ht⟩)
      z (mem_closedBall_zero_iff.mpr hz)).le
  · exact lt_of_lt_of_eq (mul_lt_mul_of_pos_right (lt_add_one _) hη) (mul_div_cancel₀ ε hp.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder
end
