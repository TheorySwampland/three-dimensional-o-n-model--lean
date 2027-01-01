module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Classification
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Product weights still classify the real orbit with a polynomial
loss in depth, including the borderline of twist one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log

open Filter Real Set
open scoped Topology

variable {a g : ℝ → ℂ} {d p : ℝ}

/-- A logarithmic loss in each node is allowed. The same polynomial
applies to all depths and both signs of the comparison parameter. -/
def Windows (a : ℝ → ℂ) (d p : ℝ) : Prop :=
  ∃ (k m : ℕ) (c q C : ℝ), 0 < k ∧ c ∈ Ioc (0:ℝ) (1/16) ∧ q ∈ Ico (0:ℝ) 1 ∧
    0 ≤ C ∧ ∀ s : ℝ, 0 < |s| → ∀ n : ℕ, 1 ≤ n → Fan.Height k n c |s|⁻¹ →
      ∃ T : Tree k n (change a d s), T.Bound (C * loss |s|⁻¹ m) p q

theorem classify (h : RealRow g a) (hd : 0 < d) (hp : p ∈ Icc (0:ℝ) 1)
    (hw : Windows a d p) :
    (∀ t, g t = a 0) ∧ (p < 1 → ∀ t, g t = 0) := by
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
  have hv := fixed h hd (hR.trans_le (le_max_left R R')) (by
    intro s hs
    obtain ⟨hr,hr'⟩ := max_le_iff.mp hs
    obtain ⟨hn,hb⟩ := hR' |s| hr'
    have hu := he |s| (by rwa [abs_abs])
    rw [abs_abs] at hu
    refine (estimate s hr _ hn hu).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (fee_bound hp hq _) (by positivity)) ha) ?_
    rw [← mul_assoc,mul_right_comm]
    exact hb.trans (sqrt_le_sqrt (depth hk hc.2 (hR.trans_le hr) hu)))
  refine ⟨fun t => (hv t).1,fun hi t => ?_⟩
  have hz := ((fee_small m ⟨hp.1,hi⟩ hq).comp hN).const_mul A
  rw [mul_zero] at hz
  have hx : Tendsto (change a d) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hz
    filter_upwards [eventually_ge_atTop R,hN.eventually (eventually_ge_atTop 1)] with s hs hn
    exact estimate s (hs.trans (le_abs_self _)) _ hn (he _ (hs.trans (le_abs_self _)))
  exact (hv t).1.trans (vanishes hd (fun t => (hv t).2) hx 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log
end
