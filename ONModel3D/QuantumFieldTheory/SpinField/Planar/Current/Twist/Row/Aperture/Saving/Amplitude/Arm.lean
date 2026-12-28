module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut.Mark

/-! Exact expansion of the two marked tables. The test observes
the two original spatial words, including all their repetitions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude

open NonGaussian Threshold Bridge Scaling.Record
open IntegerCharge.Growth.History (State)
open scoped ENNReal Classical

variable {N j : ℕ}

def leg (U : Cell N × Cell N) (u v : List (Cell N)) : Contact.Leg N :=
  ((U.1.val,U.2.val),u.reverse ++ v.tail)

def arms (x : Cell N) (U : Cell N × Cell N) (u v : List (Cell N)) :=
  Cut.pair (freeGraph betaChi_pos.le (box N)) 1 x U.1 U.2 1 u v

theorem on_arms (ν : State) (V : Contact.Annulus) (x : Cell N)
    (F : Contact.Leg N → ℝ≥0∞) :
    (∑' u, if Contact.Nearby V j x.val u then F u * (Contact.marked ν N j x.val).value u
        else 0) =
      ENNReal.ofReal (Contact.unit ν j) * ∑ U ∈ ends V N j x.val,
        ∑' u, ∑' v, F (leg U u v) * arms x U u v := by
  rw [weighted]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun U _ => ?_)
  exact Cut.marked_one (freeGraph betaChi_pos.le (box N)) 1 x U.1 U.2
    (fun w => F ((U.1.val,U.2.val),w))

def contribution (S L : ℝ) (x y : Cell N) (U W : Cell N × Cell N) :=
  ∑' u, ∑' v, ∑' w, ∑' z,
    if Contact.Clear x.val y.val S L (leg U u v) (leg W w z) then
      arms x U u v * arms y W w z else 0

theorem coupled_eq (ν : State) (V : Contact.Annulus) (S L : ℝ) (x y : Cell N) :
    ENNReal.ofReal (Contact.coupled ν V N j S L x.val y.val) =
      mean ν V N j x.val y.val (contribution S L x y) := by
  let K := fun (u v : Contact.Leg N) =>
    if Contact.Clear x.val y.val S L u v then (1:ℝ≥0∞) else 0
  let F := fun u => ∑' v, if Contact.Nearby V j y.val v then
    K u v * (Contact.marked ν N j y.val).value v else 0
  have he : ENNReal.ofReal (Contact.coupled ν V N j S L x.val y.val) =
      ∑' u, if Contact.Nearby V j x.val u then F u * (Contact.marked ν N j x.val).value u
        else 0 := by
    rw [Contact.coupled,Contact.Table.joint,
      ENNReal.ofReal_toReal (Contact.Table.joint_finite _ _ _),Contact.Table.jointRaw]
    refine tsum_congr fun u => ?_
    by_cases hu : Contact.Nearby V j x.val u
    · rw [ite_eq_left hu]
      unfold F
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun v => ?_
      by_cases hv : Contact.Nearby V j y.val v <;>
        simp [K,hu,hv,ite_mul,mul_comm]
    simp [hu]
  rw [he,on_arms,mean,sq,mul_assoc]
  unfold F
  simp_rw [on_arms ν V y]
  refine congrArg (_ * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  simp only [mul_assoc,Finset.sum_mul,← ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,
    Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun W _ => ?_)
  refine tsum_congr fun u => tsum_congr fun v => tsum_congr fun w => tsum_congr fun z => ?_
  by_cases h : Contact.Clear x.val y.val S L (leg U u v) (leg W w z) <;> simp [K,h,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude
end
