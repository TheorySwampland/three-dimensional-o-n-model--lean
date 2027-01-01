module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Remote.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A continuum center and its lattice representative differ by at most one. Enlarging the envelope by a fixed factor preserves its decay exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel.Remote

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)
open Source.Tail
open Source.Tail.Center (Window screen extra)
open Gap.Infinity (reduced reduced_bounded reduced_support reduced_invariant reduced_price reduced_mean)

variable {F : Frame} {f : Point 2 → ℝ} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B C D J K M P R p k w : ℝ}
    {n d : ℕ}
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (siteAt)
variable {c : Point 2} {j : Site} {L : ℝ}
open Separated (Sparse Thin)
open Source.Expansion renaming raw → rawValue
variable {u v δ T U t : ℝ}

theorem source_center (ht : 10^6 ≤ exp F.t) (hr : 1 ≤ R) (hfar : 10^4*R ≤ 1+‖c‖)
    (ha : 1 ≤ A) (hh : ∀ y, f y ≤ A*(1+‖y-c‖)^(-(17/4:ℝ))) :
    R ≤ ‖F.position (siteAt F c)‖ ∧ Thin F (siteAt F c) (32*A) f := by
  have hj : dist (F.position (siteAt F c)) c ≤ 1 :=
    (F.position_dist c).trans (exp_le_one_iff.mpr (neg_nonpos.mpr
      (one_le_exp_iff.mp (le_trans (by norm_num) ht))))
  constructor
  · have he := dist_triangle_left c 0 (F.position (siteAt F c))
    rw [dist_zero_right,dist_zero_right] at he
    linarith only [hfar,hj,he,hr]
  intro y
  have he := Joint.thin ha hh hj (y-F.position (siteAt F c))
  rwa [Joint.pull,sub_add_cancel] at he

theorem set_up (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : F.ρ ∈ Ioc (0:ℝ) (1/10^10)) (ht : 10^6 ≤ exp F.t) (hB : 1 ≤ B)
    (hd : 1 ≤ D) (hb : Band.Allow F.ν B D) (hp : 1 < p) (hJ : 10^6 ≤ J)
    (hK : 1 ≤ K) (hC : 1 ≤ C) (hk : Kernel.Target F.ν B p J K C)
    (hL : K ≤ exp F.t) (hf : PositiveSource f B) (ha : 1 ≤ A)
    (hh : ∀ y, f y ≤ A*(1+‖y-c‖)^(-(17/4:ℝ))) (hfar : 10^4*R ≤ 1+‖c‖)
    (hr : max K J*32^C*A^C ≤ R) :
    Core F f (siteAt F c) (32*A) B C D J K R p ∧ 1 ≤ R := by
  have ha' : 1 ≤ 32*A := by linarith only [ha]
  have he : max K J*(32*A)^C ≤ R := by
    rwa [mul_rpow (by norm_num) (zero_le_one.trans ha),← mul_assoc]
  have hl : 32*A ≤ (32*A)^C :=
    (rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_le ha' hC)
  have hs : 1 ≤ R := (one_le_mul_of_one_le_of_one_le (hK.trans (le_max_left ..))
    (ha'.trans hl)).trans he
  obtain ⟨h₁,h₂⟩ := source_center ht hs hfar ha hh
  refine ⟨⟨⟨hν,one_le_exp_iff.mp (le_trans (by norm_num) ht),⟨hρ.1,hρ.2.trans (by norm_num)⟩,
    hf,h₂,ha',hB,hb,hd⟩,hk,hJ,(mul_le_mul_of_nonneg_right (le_max_left ..)
    (zero_le_one.trans (ha'.trans hl))).trans he,hL,?_,hp,hC,hK,h₁⟩,hs⟩
  rw [le_div_iff₀ (by linarith only [hJ] : 0 < J),mul_comm]
  exact (mul_le_mul (le_max_right ..) hl (zero_le_one.trans ha')
    (zero_le_one.trans (hK.trans (le_max_left ..)))).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel.Remote
end
