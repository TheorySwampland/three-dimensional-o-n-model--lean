module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Scale.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose one finite radius for all reference points in a compact
interval of logarithmic shifts and charge the rest by the even arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Critical Filter NonGaussian Real Set MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Reference (threshold minimum allowance allowance_pos cost
  spread_pos sum_tail remote Remote decay_nonneg)
open Rigid.Special.Source.Reference renaming spread → spanBound
open scoped Topology

variable {F : Frame} {ν : State} {B h L R C D J K P M c a r s v : ℝ} {w : Site}

theorem allowance_mono (hC : 0 < C) (hs : s ≤ B) : allowance C s ≤ allowance C B := by
  have hb : spanBound s ≤ spanBound B := add_le_add
    (exp_le_exp.mpr (add_le_add_left hs _)) le_rfl
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb zero_le_two) hC.le)
    (by positivity : 0 ≤ (64:ℝ)^(7/2:ℝ)))
    (add_nonneg (integral_nonneg decay_nonneg) zero_le_one)

theorem traceSum_finite (hν : IsFreeBoundaryState betaChi ν) (B : ℝ)
    (hh : 0 < h) (hb : h ≤ traceRadius (-B)) (hP : 0 ≤ P) :
    ∃ R T H : ℝ, 0 < H ∧ ∀ {F : Frame} {s L c M r a : ℝ},
      F.ν = ν → T ≤ F.t → |s| ≤ B → R ≤ L → L ≤ exp (c*M) →
      128 ≤ h*exp F.t → h/64 ∈ Icc (exp (-(c*M))) (exp (c*M)) →
      r ∈ Icc (0:ℝ) (1/2) → 0 < a → Primitive F.ν F.V (exp F.t) M c P r a F.A →
      |F.traceSum L h (F.tracePoint s 0)| ≤ H*a := by
  obtain ⟨E⟩ := Count.estimate hν
  obtain ⟨K,p⟩ := windowPrice hν
  obtain ⟨D,hD,hc⟩ := Gap.Compact.productControl hν Current.bounded_twist
  obtain ⟨k,N,q,C,hk,hN,hq,hC,he⟩ := remote hν
  let R := minimum k B
  have hR : 128 ≤ R := le_max_left ..
  have hR' : 0 < R := by linarith only [hR]
  have h₁ := allowance_pos hC B
  have h₂ := traceBudget_nonneg K B (h/64)
  have h₃ := E.positive
  refine ⟨R,max (threshold 64 (-B)) (threshold N (-B)),
    1 + (allowance C B * P * R^(-(1/4:ℝ)) +
      (27*9^3*R^3)*(D^3*E.B^2*traceBudget K B (h/64) *
        (P*((h/64)^3)⁻¹*(h/64)^(-(1/2:ℝ))))),by positivity,?_⟩
  intro F s L c M r a hF ht hs hL hu h₀ hi hr ha hf
  subst ν
  obtain ⟨ht',ht''⟩ := max_le_iff.mp ht
  have hf' : 1 ≤ R*exp F.t := (show 1 ≤ R by linarith only [hR]).trans
    (le_mul_of_one_le_right hR'.le (one_le_exp ((le_max_left ..).trans ht')))
  have hs' : spanBound s ≤ spanBound B := add_le_add
    (exp_le_exp.mpr (by linarith only [(abs_le.mp hs).2] : s+1 ≤ B+1)) le_rfl
  have hq' : minimum k s ≤ R := max_le_max le_rfl
    (mul_le_mul_of_nonneg_left hs' (by positivity))
  have ht₀ : threshold N s ≤ F.t := (max_le_max le_rfl
    (sub_le_sub_left (abs_le.mp hs).1 _)).trans ht''
  have ha' := sum_tail hC hk hN hq he ht₀ hq' hL hu hr hP ha hf
    (by simp : |(0:ℝ)| ≤ 1) h
  have hb' := p.fixed E hD hc ht' hs (by simp : |(0:ℝ)| ≤ 1) hh hb hf' h₀ hi hr hP ha hf
  have h₄ := (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans ha')).trans
    (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (allowance_mono hC (abs_le.mp hs).2) hP) ha.le)
      (by positivity)) hb')
  exact h₄.trans (by linarith only [ha])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
