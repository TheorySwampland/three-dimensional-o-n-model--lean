module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Remote.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A distance of at least ten thousand observation radii is sufficient, without an upper bound on the distance or on the partition function. -/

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

theorem result (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B) :
    ∃ δ > (0:ℝ), ∃ K ≥ (1:ℝ), ∃ C ≥ (1:ℝ), Target ν B δ K C := by
  obtain ⟨p,hp,J,hJ,K,hK,C,hC,hk⟩ := Kernel.result hν hB
  obtain ⟨D,hD,hb⟩ := Band.allow hν hB
  obtain ⟨T,_,hc⟩ := Gap.Compact.productControl hν Current.bounded_twist
  obtain ⟨U,hu⟩ := Price.rate
  let M := max (max K (10^6)) (max (max K J*32^C) (cost D T U J K*32^C))
  have h₁ : K ≤ M := le_max_of_le_left (le_max_left ..)
  have h₂ : 10^6 ≤ M := le_max_of_le_left (le_max_right ..)
  have h₃ : max K J*32^C ≤ M := le_max_of_le_right (le_max_left ..)
  have h₄ : cost D T U J K*32^C ≤ M := le_max_of_le_right (le_max_right ..)
  let δ := min (1/4) (p-1)
  have hd : 0 < δ := lt_min (by norm_num) (by linarith only [hp])
  have hd' : 1+δ ≤ 5/4 := by unfold δ; linarith only [min_le_left (1/4:ℝ) (p-1)]
  have hp' : 1+δ ≤ p := by unfold δ; linarith only [min_le_right (1/4:ℝ) (p-1)]
  refine ⟨δ,hd,M,hK.trans h₁,C,hC,?_⟩
  intro F hF hρ ht f hf A ha c hh R hr hfar he X hx hs hz
  subst ν
  have hA := zero_lt_one.trans_le ha
  obtain ⟨hcore,hR⟩ := set_up hν hρ (h₂.trans ht) hB hD hb hp hJ hK hC hk
    (h₁.trans ht) hf ha hh hfar ((mul_le_mul_of_nonneg_right h₃ (by positivity)).trans hr)
  have ho : Observer F R X := ⟨⟨h₂.trans ht,hR,hρ⟩,hx,hs,hz⟩
  have hm := zero_lt_one.trans_le (Frame.mass_one hν hρ.1 hf.toCompactSource hf.nonneg)
  have hr₀ := zero_lt_one.trans_le hR
  have hn := prediction_nonneg X (Count.inner (exp F.t) R)
  refine (estimate ho hcore hc hu he hd' hp').trans ?_
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 32) hA.le,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₄ (by positivity)) (by positivity)) hn)
    hm.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel.Remote
end
