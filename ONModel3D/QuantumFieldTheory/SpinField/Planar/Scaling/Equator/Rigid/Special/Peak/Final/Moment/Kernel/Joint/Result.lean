module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Joint.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the prediction of the translated core with the prediction of a bounded observable using two disjoint boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel.Joint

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

theorem result (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B) :
    ∃ p > (1:ℝ), ∃ J ≥ (10^6:ℝ), ∃ K ≥ (1:ℝ), ∃ C ≥ (1:ℝ), Target ν B p J K C := by
  obtain ⟨p,hp,J,hJ,K,hK,C,hC,hk⟩ := Kernel.result hν hB
  obtain ⟨D,hD,hd⟩ := Thermal.Exclusion.Wall.Prediction.pin Current.bounded_twist
  let H := max (10*(8*J)) (max K (max (8*K*32^C) (D^2*K*32^C*8^p)))
  have hj : 10*(8*J) ≤ H := le_max_left ..
  have hm : K ≤ H := le_max_of_le_right (le_max_left ..)
  have hl : 8*K*32^C ≤ H := le_max_of_le_right (le_max_of_le_right (le_max_left ..))
  have hh : D^2*K*32^C*8^p ≤ H := le_max_of_le_right (le_max_of_le_right (le_max_right ..))
  refine ⟨p,hp,8*J,by linarith only [hJ],H,hK.trans hm,C,hC,?_⟩
  intro F hF hρ ht f hf A hA c hc hL
  let L := 1 + ‖c‖
  let j := siteAt F c
  have ha := zero_lt_one.trans_le hA
  have ha' : 1 ≤ A^C := one_le_rpow hA (zero_le_one.trans hC)
  have h₀ := (le_mul_of_one_le_right (zero_le_one.trans (hK.trans hm)) ha').trans hL
  have h₁ : Setting F c (8*J) L :=
    ⟨by linarith only [hJ,hj,ht],hρ,rfl,by linarith only [hJ],hj.trans h₀⟩
  have h₂ : K*(32*A)^C ≤ L/8 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8),mul_rpow (by norm_num) ha.le]
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right hl (zero_le_one.trans ha')).trans hL)
  have hu := hk F hF hρ (hm.trans ht) _ (source hf F j) (32*A) (by linarith only [hA])
    (thin hA hc h₁.near) (L/8) h₂
  dsimp only at hu
  have hr : 0 < L := by unfold L; positivity
  have hpow : (L/8)^(-p) = L^(-p)*8^p := by
    rw [div_rpow hr.le (by norm_num),div_eq_mul_inv,← rpow_neg (by norm_num : (0:ℝ) ≤ 8),neg_neg]
  rw [show L/8/J = L/(8*J) by rw [div_mul_eq_div_div], hpow,mul_rpow (by norm_num) ha.le] at hu
  have hν' : IsFreeBoundaryState betaChi F.ν := by rwa [hF]
  have hw : F.mass (F.removed (L/(8*J)) j f) =
      F.mass (F.removed (L/(8*J)) 0 (pull F j f)) := by
    rw [Frame.mass,Frame.mass,move_weight]
    exact Displacement.shift_mean hν'
      (Frame.covered_weight hρ.1 ((source hf F j).toCompactSource.removed F _ _)).1 j
  refine ⟨h₁.empty f,h₁.full f,fun Y hY hy => ?_⟩
  obtain ⟨hs,hz⟩ := step h₁ hν' hf hD hd hY hy
  refine ⟨hs,?_⟩
  have hi := prediction_nonneg Y (Count.inner (exp F.t) (L/8))
  have ht' : 0 ≤ F.mass (F.removed (L/(8*J)) 0 (pull F j f)) :=
    integral_nonneg fun _ => (exp_pos _).le
  have he := mul_le_mul_of_nonneg_right hh (show 0 ≤ A^C*L^(-p)*
    prediction Y (Count.inner (exp F.t) (L/8))*F.mass (F.removed (L/(8*J)) 0 (pull F j f))
    by positivity)
  refine hz.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hi) (sq_nonneg D)).trans ?_)
  refine le_trans ?_ (he.trans_eq ?_)
  · exact le_of_eq (by ring)
  rw [← hw]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel.Joint
end
