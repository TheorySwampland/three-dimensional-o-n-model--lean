module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ShiftedBox
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Project a signed product on separated groups before projecting
onto an enclosing wall. Both steps use the same conditional kernel.
This identity holds for each exterior configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Critical Finset NonGaussian QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Prediction

variable {I : Type} [Fintype I] [DecidableEq I] {Ω : Finset Site}
  {z : I → Site} {r : I → ℕ} {F : I → Observable} {s : Finset I}

def joint (z : I → Site) (F : I → Observable) : Observable :=
  fun σ => ∏ i, F i (shift (z i) σ)

omit [DecidableEq I] in
theorem joint_bounded (z : I → Site) (hF : ∀ i, IsBoundedObservable (F i)) :
    IsBoundedObservable (joint z F) :=
  IsBoundedObservable.prod _ fun i => (hF i).translate (z i)

private theorem resample (hz : Clear z r s) (hF : ∀ i, IsBoundedObservable (F i))
    (hd : ∀ i, DependsOn (F i) (box (max 1 (r i)) : Set Site))
    {i : I} (hi : i ∈ s) :
    gibbsAverage (move (z i) (box (r i - 1))) (joint z F) =
      fun σ => gibbsAverage (box (r i - 1)) (F i) (shift (z i) σ) *
        ∏ j ∈ univ.erase i, F j (shift (z j) σ) := by
  let D := move (z i) (box (r i - 1))
  let H := fun σ => ∏ j ∈ univ.erase i, F j (shift (z j) σ)
  have hh (σ : SpinConfiguration 2) (η : Pattern 2 D) : H (fillRegion D σ η) = H σ := by
    refine prod_congr rfl fun j hj => hd j fun u hu => ?_
    have hn : z j + u ∉ D := by
      intro he
      exact hz.remote hi (ne_of_mem_erase hj).symm hu
        ((mem_move (z i) _).mp (by simpa using he))
    simp only [shift,fillRegion,dite_eq_right hn]
  funext σ
  have he := congrFun (gibbsAverage_shift (hF i).1 (z i) (box (r i - 1))) σ
  rw [Function.comp_apply] at he
  rw [he,gibbsAverage_finite (joint_bounded z hF).1,gibbsAverage_finite
    ((hF i).1.comp (continuous_shift (z i)).measurable)]
  change finiteExpectation betaChi D _ (fun η => joint z F (fillRegion D σ η)) =
    finiteExpectation betaChi D _ (fun η => F i (shift (z i) (fillRegion D σ η))) * H σ
  have e (τ : SpinConfiguration 2) : joint z F τ = F i (shift (z i) τ) * H τ :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  simp only [e,hh,← integral_patternLaw,MeasureTheory.integral_mul_const]

theorem tower (hz : Clear z r s)
    (hc : ∀ i ∈ s, move (z i) (box (r i - 1)) ⊆ Ω)
    (hF : ∀ i, IsBoundedObservable (F i))
    (hd : ∀ i, DependsOn (F i) (box (max 1 (r i)) : Set Site)) :
    gibbsAverage Ω (joint z F) = gibbsAverage Ω (joint z (project r F s)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show Prediction.project r F ∅ = F by funext i; simp [Prediction.project]]
  | @insert i s hi ih =>
    have hh : Clear z r s := fun j hj => hz j (mem_insert_of_mem hj)
    have hi' := mem_insert_self i s
    have hr := fun j hj => (hh j hj).1
    have hb : ∀ i, IsBoundedObservable (project r F s i) := bounded hF
    rw [ih hh (fun j hj => hc _ (mem_insert_of_mem hj)),
      ← gibbsAverage_tower (hc i hi') (joint_bounded z hb),
      resample hz hb (localize hr hF hd) hi']
    refine congrArg _ (funext fun σ => ?_)
    rw [joint,← mul_prod_erase _ _ (mem_univ i)]
    have hx : project r F s i = F i := ite_eq_right hi
    have hy : project r F (insert i s) i = gibbsAverage (box (r i - 1)) (F i) :=
      ite_eq_left hi'
    rw [hx,hy]
    exact congrArg (_ * ·) (prod_congr rfl fun j hj => by simp [Prediction.project,ne_of_mem_erase hj])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
