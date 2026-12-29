module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Green
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Law

/-! The actual reverse resolvent commutes with prediction and solves
the ordinary Poisson equation on both sides. The same sum preserves
a stable erased subspace because conditioning is bounded in L². -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center.Test

open Reference Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Layer (unitTest average reverse_mean reverse_unit average_unit eliminate_mean)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular eliminate)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    (e : Estimates hk)

theorem orbit_zero (x : regular hk) : orbit e x 0 = x - average hk x • unitTest e := by
  apply Subtype.ext
  change (Orbit.step hk ^ 0) x.val - _ = _
  rw [pow_zero]
  rfl

theorem orbit_succ (x : regular hk) (t : ℕ) :
    orbit e x (t+1) = LocalTest.reverse e (orbit e x t) := by
  apply Subtype.ext
  change centered hk (t+1) x.val = Orbit.step hk (centered hk t x.val)
  rw [centered,centered,pow_succ',mul_apply_eq_comp,map_sub,map_smul,Orbit.constant]

theorem orbit_reverse (x : regular hk) (t : ℕ) :
    orbit e (LocalTest.reverse e x) t = orbit e x (t+1) := by
  apply Subtype.ext
  change centered hk t (Orbit.step hk x.val) = centered hk (t+1) x.val
  rw [centered,centered,pow_succ,mul_apply_eq_comp,Orbit.mean]

theorem commute (x : regular hk) :
    LocalTest.reverse e (green e x) = green e (LocalTest.reverse e x) := by
  have ht := (Orbit.step hk).hasSum (green_sum e x)
  apply Subtype.ext
  apply ht.unique
  refine (green_sum e (LocalTest.reverse e x)).congr_fun fun t => ?_
  rw [orbit_reverse,orbit_succ]
  rfl

theorem poisson : Poisson (LocalTest.reverse e) (green e) (average hk) (unitTest e) := by
  refine ⟨average_unit e,reverse_unit e,reverse_mean e,?_,fun x => ?_⟩
  · have he (t) : orbit e (unitTest e) t = 0 := by
      induction t with
      | zero => rw [orbit_zero,average_unit,one_smul,sub_self]
      | succ t ih => rw [orbit_succ,ih,map_zero]
    apply Subtype.ext
    rw [← (green_sum e _).tsum_eq]
    simp only [he,Submodule.coe_zero,tsum_zero]
  apply Subtype.ext
  rw [Submodule.coe_sub,← (green_sum e _).tsum_eq,← (green_sum e _).tsum_eq,
    (summable e x).tsum_eq_zero_add]
  simp_rw [orbit_reverse]
  rw [add_sub_cancel_right,orbit_zero]

theorem erased (h : ∀ x, eliminate e 0 x = 0 → eliminate e 0 (LocalTest.reverse e x) = 0)
    (x : regular hk) (hx : eliminate e 0 x = 0) : eliminate e 0 (green e x) = 0 := by
  have hz : average hk x = 0 := by rw [← eliminate_mean e 0 x,hx,map_zero]
  have hu (t) : eliminate e 0 (orbit e x t) = 0 := by
    induction t with
    | zero => rw [orbit_zero,hz,zero_smul,sub_zero,hx]
    | succ t ih => rw [orbit_succ]; exact h _ ih
  apply Subtype.ext
  change LocalTest.condition q 0 (green e x).val = 0
  rw [← (green_sum e _).tsum_eq,ContinuousLinearMap.map_tsum _ (summable e x)]
  have he (t) : LocalTest.condition q 0 (orbit e x t).val = 0 :=
    congrArg Subtype.val (hu t)
  simp only [he,tsum_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center.Test
end
