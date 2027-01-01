module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Target
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the prediction gain to the centered internal average while charging the original noninvariant observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel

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

def Gain (ν : ProbabilityMeasure (SpinConfiguration 2)) (p C : ℝ) (n d : ℕ) : Prop :=
  ∀ i ≥ n, ∀ j ≥ d*i, ∀ X : Observable,
    IsBoundedObservable X → DependsOn X (box i : Set Site) →
      prediction (reduced ν X) j ≤ C*((i:ℝ)/j)^p*prediction X i

theorem gain (hν : IsFreeBoundaryState betaChi ν) :
    ∃ p ∈ Ioc (1:ℝ) (9/8), ∃ C > (0:ℝ), ∃ n d : ℕ, 1 ≤ d ∧ Gain ν p C n d := by
  obtain ⟨q,B,d,hq,hB,hd,hg⟩ := Gap.Infinity.gain hν Current.bounded_twist
  obtain ⟨D,hD,hc⟩ := Gap.Compact.productControl hν Current.bounded_twist
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  refine ⟨min q (9/8),⟨lt_min hq (by norm_num),min_le_right ..⟩,
    B*(1+D),by positivity,max 2 N,d,hd,?_⟩
  intro i hi j hj X hX hs
  have h₁ := (le_max_left ..).trans hi
  have h₂ := (Nat.le_mul_of_pos_left i hd).trans hj
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hp := hN i ((le_max_right ..).trans hi) _ (reduced_bounded ν hX)
    (reduced_support ν hs) (reduced_invariant ν ⟨hX,_,hs⟩) (reduced_mean ν hX) j hj
  have hv : ((i:ℝ)/j)^q ≤ ((i:ℝ)/j)^min q (9/8) :=
    rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one hj').mpr (by exact_mod_cast h₂)) (min_le_left ..)
  exact hp.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hv hB.le)
    (reduced_price hc hD h₁ hX hs) (prediction_nonneg ..) (by positivity)).trans_eq (by ring))

theorem wall_le (F : Frame) (R : ℝ) : Source.Tail.wall F R ≤ Count.inner (exp F.t) R := by
  unfold Source.Tail.wall Count.inner
  rcases le_total 0 R with hr|hr
  · exact Nat.floor_mono (by linarith only [mul_nonneg hr (exp_pos F.t).le])
  rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hr (exp_pos _).le) (by norm_num))]
  exact Nat.zero_le _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel
end
