module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Summation

/-! The centered reverse orbit has a Poisson sum in the ordinary
space of regular tests. Every finite moment and spatial weight has
its own bound, inherited from the orbit estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center.Test

open Reference Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Moment
open Meet.Restart.Layer (unitTest average reverse_mean reverse_unit average_unit)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    (e : Estimates hk)

def orbit (x : LocalTest.regular hk) (t : ℕ) : LocalTest.regular hk :=
  ⟨centered hk t x.val,regular_centered e t x⟩

theorem summable_size (x : LocalTest.regular hk) (k p : ℕ) (hp : 2 ≤ p) :
    Summable (fun t => size hk k p (orbit e x t).val) := by
  obtain ⟨r,C,hr,hu,_,h⟩ := Moment.decay e k p hp
  exact Summable.of_nonneg_of_le (fun t => size_nonneg ..) (fun t => h t x)
    (((summable_geometric_of_lt_one hr.le hu).mul_right C).mul_right _)

theorem summable (x : LocalTest.regular hk) :
    Summable (fun t => (orbit e x t).val) :=
  (summable_norm (summable_size e x 0 2 le_rfl)).of_norm

theorem orbit_add (x y : LocalTest.regular hk) (t : ℕ) :
    (orbit e (x+y) t).val = (orbit e x t).val + (orbit e y t).val := by
  simp only [orbit,centered,Submodule.coe_add,map_add,add_smul,add_sub_add_comm]

theorem orbit_smul (a : ℝ) (x : LocalTest.regular hk) (t : ℕ) :
    (orbit e (a • x) t).val = a • (orbit e x t).val := by
  simp only [orbit,centered,Submodule.coe_smul_of_tower,map_smul,smul_sub,smul_smul,
    smul_eq_mul]

def green : Module.End ℝ (LocalTest.regular hk) where
  toFun x := ⟨∑' t, (orbit e x t).val,regular_sum (summable_size e x)⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [orbit_add,Submodule.coe_add]
    exact (summable e x).tsum_add (summable e y)
  map_smul' a x := by
    apply Subtype.ext
    simp only [orbit_smul,Submodule.coe_smul_of_tower,RingHom.id_apply]
    exact (summable e x).tsum_const_smul a

theorem green_sum (x : LocalTest.regular hk) :
    HasSum (fun t => (orbit e x t).val) (green e x).val := (summable e x).hasSum

theorem green_bound (k p : ℕ) (hp : 2 ≤ p) :
    ∃ B ≥ (0:ℝ), ∀ x : LocalTest.regular hk,
      size hk k p (green e x).val ≤ B * size hk (input k) (2*p) x.val := by
  obtain ⟨r,C,hr,hu,hC,h⟩ := Moment.decay e k p hp
  have hs := (summable_geometric_of_lt_one hr.le hu).mul_right C
  refine ⟨∑' t : ℕ, r^t*C,tsum_nonneg fun t => mul_nonneg (pow_nonneg hr.le t) hC,fun x => ?_⟩
  refine (sum_le hp (summable e x) (summable_size e x k p hp)).trans ?_
  rw [← hs.tsum_mul_right]
  exact (summable_size e x k p hp).tsum_le_tsum (fun t => h t x) (hs.mul_right _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center.Test
end
