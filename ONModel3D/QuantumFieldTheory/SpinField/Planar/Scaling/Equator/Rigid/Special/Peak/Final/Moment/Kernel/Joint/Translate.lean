module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Joint.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Band.Source
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recenter the field at a lattice point. Its smoothed magnetic weight, partition function and centered scalar projection use exactly the same translation. -/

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

def pull (F : Frame) (j : Site) (f : Point 2 → ℝ) (x : Point 2) := f (x+F.position j)

theorem source (hf : PositiveSource f B) (F : Frame) (j : Site) : PositiveSource (pull F j f) B :=
  ⟨⟨(measurePreserving_add_right volume (F.position j)).integrable_comp_of_integrable hf.integrable,
    hf.compact.comp_homeomorph (Homeomorph.addRight _)⟩,fun x => hf.range (x+F.position j)⟩

theorem thin (ha : 1 ≤ A) (hh : ∀ y, f y ≤ A*(1+‖y-c‖)^(-(17/4:ℝ)))
    (hj : dist (F.position j) c ≤ 1) : Band.Thin (32*A) (pull F j f) := by
  intro y
  have ht : (1+‖y‖)/2 ≤ 1+‖y+F.position j-c‖ := by
    rw [dist_eq_norm] at hj
    rw [add_sub_assoc]
    have h := norm_le_norm_sub_add y (-(F.position j-c))
    rw [sub_neg_eq_add,norm_neg] at h
    linarith only [hj,h,norm_nonneg (y+(F.position j-c))]
  have hp : 0 < 1+‖y‖ := by positivity
  have ha' := zero_lt_one.trans_le ha
  have hl := rpow_le_rpow_of_nonpos (half_pos hp) ht (by norm_num : -(17/4:ℝ) ≤ 0)
  have he : (2:ℝ)^(17/4:ℝ) ≤ 32 :=
    (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (17/4:ℝ) ≤ 5)).trans (by norm_num)
  refine (hh _).trans ((mul_le_mul_of_nonneg_left hl ha'.le).trans ?_)
  rw [div_rpow hp.le (by norm_num),rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
  have hg := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ A*(1+‖y‖)^(-(17/4:ℝ)))
  refine le_trans ?_ (hg.trans_eq ?_)
  · exact le_of_eq (by ring)
  ring

theorem move_weight (F : Frame) (j : Site) (f : Point 2 → ℝ) (k : ℝ) :
    F.weight (F.removed k j f) = shift j (F.weight (F.removed k 0 (pull F j f))) := by
  funext σ
  change exp (∫ x, F.removed k j f x * F.point x σ) = _
  rw [← integral_add_right_eq_self _ (F.position j)]
  simp only [Frame.removed,add_sub_cancel_right,Frame.point_shift]
  change _ = exp (∫ x, F.removed k 0 (pull F j f) x * shift j (F.point x) σ)
  simp only [Frame.removed,pull,Frame.position_zero,sub_zero]

theorem move_reduced (hν : IsFreeBoundaryState betaChi ν) (hx : IsBoundedObservable X) (j : Site) :
    reduced ν (shift j X) = shift j (reduced ν X) := by
  have hh : internalAverage (shift j X) = shift j (internalAverage X) := rfl
  funext σ
  simp only [reduced,hh,Mesh.Grid.centered,Displacement.shift_mean hν hx.internalAverage.1]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel.Joint
end
