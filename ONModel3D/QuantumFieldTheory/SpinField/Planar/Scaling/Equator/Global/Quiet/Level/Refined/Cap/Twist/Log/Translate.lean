module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Classify
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounds on the translated row alone. Neither a second orbit
nor an identity with a shifted second orbit enters these estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log

open Filter Real Set
open scoped Topology

variable {a g : ℝ → ℂ} {d p : ℝ}

theorem changes (hp : p ∈ Icc (0:ℝ) 1) (hw : Windows a d p) :
    (∃ R > (0:ℝ), ∀ s : ℝ, R ≤ |s| → ‖change a d s‖ ≤ √|s|) ∧
    (p < 1 → Tendsto (change a d) atTop (𝓝 0)) := by
  obtain ⟨k,m,c,q,C,hk,hc,hq,hC,ht⟩ := hw
  obtain ⟨D,hD,hl⟩ := logarithm hk hc.1 hc.2 m
  obtain ⟨N,hN,R,hR,he⟩ := Fan.depth hk hc.1
  let A := (k:ℝ)*C*D
  have ha : 0 ≤ A := by unfold A; positivity
  have estimate (s : ℝ) (hs : R ≤ |s|) (n : ℕ) (hn : 1 ≤ n) (hu : Fan.Height k n c |s|⁻¹) :
      ‖change a d s‖ ≤ A*((n:ℝ)^m*fee p q n) := by
    obtain ⟨T,hT⟩ := ht s (hR.trans_le hs) n hn hu
    have hv : 0 ≤ fee p q n :=
      add_nonneg (pow_nonneg hp.1 _) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg hq.1 _))
    refine (T.estimate hT).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hl n hn _ hu) hC) (Nat.cast_nonneg k)) hv).trans_eq ?_
    unfold A
    ring
  obtain ⟨R',hR'⟩ := eventually_atTop.1 ((hN.eventually (eventually_ge_atTop 1)).and
    (hN.eventually (slower m (A*(1+(1-q)⁻¹)))))
  refine ⟨⟨max R R',hR.trans_le (le_max_left ..),?_⟩,fun hi => ?_⟩
  · intro s hs
    obtain ⟨hr,hr'⟩ := max_le_iff.mp hs
    obtain ⟨hn,hb⟩ := hR' |s| hr'
    have hu := he |s| (by rwa [abs_abs])
    rw [abs_abs] at hu
    refine (estimate s hr _ hn hu).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (fee_bound hp hq _) (by positivity)) ha) ?_
    rw [← mul_assoc,mul_right_comm]
    exact hb.trans (sqrt_le_sqrt (depth hk hc.2 (hR.trans_le hr) hu))
  have hz := ((fee_small m ⟨hp.1,hi⟩ hq).comp hN).const_mul A
  rw [mul_zero] at hz
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [eventually_ge_atTop R,hN.eventually (eventually_ge_atTop 1)] with s hs hn
  exact estimate s (hs.trans (le_abs_self _)) _ hn (he _ (hs.trans (le_abs_self _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log
end
