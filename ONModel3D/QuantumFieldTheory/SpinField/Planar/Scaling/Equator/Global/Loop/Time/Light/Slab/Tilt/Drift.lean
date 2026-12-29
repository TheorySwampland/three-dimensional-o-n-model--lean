module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Around.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Layer

/-! # Ordinary time transfer at a moving transverse origin -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt

open StatisticalMechanics Cylinder Filter
open scoped ComplexOrder Topology Matrix.Norms.L2Operator Matrix


open NonGaussian (betaChi)

variable (n : ℕ) (m b : ℕ+)

/-- A translated section in the coordinates (time, time + x, y).
It is defined for an arbitrary spatial period. -/
def drift (k : ℤ) : Flat.Layer n m b ≃ Flat.Layer n m b where
  toFun x i := x (i + ((k : ZMod m.val),(0 : ZMod b.val)))
  invFun x i := x (i - ((k : ZMod m.val),(0 : ZMod b.val)))
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem drift_apply (k : ℤ) (x : Flat.Layer n m b) (i : Flat.Section m b) :
    drift n m b k x i = x (i + ((k : ZMod m.val),(0 : ZMod b.val))) := rfl

@[simp] theorem drift_zero (x : Flat.Layer n m b) : drift n m b 0 x = x := by
  funext i
  rw [drift_apply,Int.cast_zero]
  exact congrArg x (add_zero i)

theorem drift_add (j k : ℤ) (x : Flat.Layer n m b) :
    drift n m b j (drift n m b k x) = drift n m b (j+k) x := by
  funext i
  simp only [drift_apply,add_assoc,Prod.mk_add_mk,Int.cast_add,add_zero]

theorem drift_symm (k : ℤ) : (drift n m b k).symm = drift n m b (-k) := by
  apply Equiv.ext
  intro x
  funext i
  simp [drift,sub_eq_add_neg]

abbrev spanWeight (x : Flat.Layer n m b) : ℝ :=
  Kernel.half betaChi (Angular.canonical n) (·+(1,0)) (·+(0,1)) x

theorem spanWeight_drift (k : ℤ) (x : Flat.Layer n m b) :
    spanWeight n m b (drift n m b k x) = spanWeight n m b x := by
  let S := Angular.canonical n
  let F (i : Flat.Section m b) :=
    Kernel.bond (betaChi/2) (S (x i)) (S (x (i+(1,0)))) *
      Kernel.bond (betaChi/2) (S (x i)) (S (x (i+(0,1))))
  refine Eq.trans ?_ (Equiv.prod_comp (Equiv.addRight ((k:ZMod m.val),(0:ZMod b.val))) F)
  unfold spanWeight Kernel.half
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [drift_apply,Equiv.coe_addRight,F,S,add_right_comm i (1,0) ((k:ZMod m.val),0),
    add_right_comm i (0,1) ((k:ZMod m.val),0)]

theorem layer_drift (k : ℤ) (x y : Flat.Layer n m b) :
    Flat.layer n m b (drift n m b k x) (drift n m b k y) = Flat.layer n m b x y := by
  have hv : Kernel.vertical betaChi (Angular.canonical n) (drift n m b k x) (drift n m b k y) =
      Kernel.vertical betaChi (Angular.canonical n) x y :=
    Equiv.prod_comp (Equiv.addRight ((k:ZMod m.val),(0:ZMod b.val)))
      (fun i => Kernel.bond betaChi (Angular.canonical n (x i)) (Angular.canonical n (y i)))
  have hx := spanWeight_drift n m b k x
  have hy := spanWeight_drift n m b k y
  unfold spanWeight at hx hy
  simp only [Flat.layer,Kernel.complexTransfer,Matrix.map_apply,Kernel.transfer,hx,hy,hv]

/-- Ordinary time transfer when the transverse coordinate advances
one site at each step. -/
def drifting : Matrix (Flat.Layer n m b) (Flat.Layer n m b) ℂ :=
  Matrix.of fun x y => Flat.layer n m b x (drift n m b 1 y)

theorem drifting_apply (x y : Flat.Layer n m b) :
    drifting n m b x y = Flat.layer n m b x (drift n m b 1 y) := rfl

theorem drifting_step (x y : Flat.Layer n m b) (k : ℤ) :
    drifting n m b x y = Flat.layer n m b (drift n m b k x) (drift n m b (k+1) y) := by
  rw [drifting_apply,← drift_add,layer_drift]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt
end
