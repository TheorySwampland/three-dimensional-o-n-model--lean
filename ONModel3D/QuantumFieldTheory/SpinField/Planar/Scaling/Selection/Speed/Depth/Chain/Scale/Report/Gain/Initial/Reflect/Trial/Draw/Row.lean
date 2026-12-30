module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Row

/-! Marginal control of a nonnegative cost on pairs. The first
marginal can be used on any one of the specified local windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset Reference StatisticalMechanics
open Meet.Reading (project)
open Recovery.Letter (Word)
open scoped Classical

variable {A : Type} [Nonempty A] {R m n r : ℕ} {v : Site}

theorem slice_agree {x y : Word A R} (he : slice v m x = slice v m y) :
    ∀ j ∈ move v (box m), Carrier.extend x j = Carrier.extend y j := by
  intro j hj
  have hm : j - v ∈ box m := (mem_move v (j-v)).mp (by rwa [add_sub_cancel])
  have h : Carrier.extend x (v + (j-v)) = Carrier.extend y (v + (j-v)) := congrFun he ⟨j-v,hm⟩
  rwa [add_sub_cancel] at h

theorem outer_letters {x z : Word A R} (he : project (S := box R \ box r) sdiff_subset x =
    project sdiff_subset z) : ∀ j ∉ box r, Carrier.extend x j = Carrier.extend z j := by
  intro j hj
  by_cases h : j ∈ box R
  · simp only [Carrier.extend,dite_eq_left h]
    exact congrFun he ⟨j,mem_sdiff.mpr ⟨h,hj⟩⟩
  simp only [Carrier.extend,dite_eq_right h]

variable [Fintype A] [MeasurableSpace A] {p : Letters A} {D : ℝ} {ξ : Word A R → Word A R → ℝ}

/-- Conditions on a trial coupling, without a normalization requirement. -/
structure Admissible (p : Letters A) (m r n : ℕ) (D : ℝ) (ξ : Word A R → Word A R → ℝ) : Prop where
  nonneg : ∀ x z, 0 ≤ ξ x z
  outer : ∀ x z, ξ x z ≠ 0 → ∀ j ∉ box r, Carrier.extend x j = Carrier.extend z j
  column : ∀ z, ∑ x, ξ x z ≤ D * entries p (box R) z
  row : LocalRows p m n D ξ

theorem Admissible.right (h : Admissible p m r n D ξ) {F : Word A R → ℝ} (hF : ∀ z, 0 ≤ F z) :
    (∑ x, ∑ z, ξ x z * F z) ≤ D * ∑ z, entries p (box R) z * F z := by
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.column z) (hF z)

variable [MeasurableSingletonClass A]

theorem Admissible.left (h : Admissible p m r n D ξ) (hp : Homogeneous p)
    (hv : v ∈ box n) (hw : move v (box m) ⊆ box R)
    {F : Word A R → ℝ} (hF : ∀ x, 0 ≤ F x)
    (he : ∀ x y, (∀ j ∈ move v (box m), Carrier.extend x j = Carrier.extend y j) → F x = F y) :
    (∑ x, ∑ z, ξ x z * F x) ≤ D * ∑ x, entries p (box R) x * F x := by
  let g := slice (A := A) (R := R) v m
  rw [← sum_fiberwise univ g (fun x => ∑ z, ξ x z * F x),
    ← sum_fiberwise univ g (fun x => entries p (box R) x * F x),mul_sum]
  refine sum_le_sum fun y _ => ?_
  let X := univ.filter fun x => g x = y
  rcases X.eq_empty_or_nonempty with hx | ⟨a,ha⟩
  · unfold X at hx
    rw [hx,sum_empty,sum_empty,mul_zero]
  have hv' (x : Word A R) (hx : x ∈ X) : F x = F a :=
    he x a (slice_agree ((mem_filter.mp hx).2.trans (mem_filter.mp ha).2.symm))
  calc
    _ = (∑ x ∈ X, ∑ z, ξ x z) * F a := by
      rw [sum_mul]
      exact sum_congr rfl fun x hx => by rw [hv' x hx,sum_mul]
    _ ≤ D * entries p (box m) y * F a := mul_le_mul_of_nonneg_right (h.row v hv y) (hF a)
    _ = _ := by
      rw [← slice_mass hp hw y,mul_assoc,sum_mul]
      exact congrArg (D * ·) (sum_congr rfl fun x hx => by rw [hv' x hx])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
