module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Drift.Path
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Drift.Path
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Mark.Read

/-! # Ordinary time transfer at a moving transverse origin -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Tilt (drift drift_apply drift_zero drift_add driftPerm mul_driftPerm_apply
  driftPerm_unitary trace_pow_mul_norm_le)
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

variable (β : Length.Band) (n : ℕ) (m b : ℕ+)

abbrev spanWeight (x : Flat.Layer n m b) : ℝ :=
  Kernel.half (β : ℝ) (Angular.canonical n) (·+(1,0)) (·+(0,1)) x

theorem spanWeight_drift (k : ℤ) (x : Flat.Layer n m b) :
    spanWeight β n m b (drift n m b k x) = spanWeight β n m b x := by
  let S := Angular.canonical n
  let F (i : Flat.Section m b) :=
    Kernel.bond ((β : ℝ)/2) (S (x i)) (S (x (i+(1,0)))) *
      Kernel.bond ((β : ℝ)/2) (S (x i)) (S (x (i+(0,1))))
  refine Eq.trans ?_ (Equiv.prod_comp (Equiv.addRight ((k:ZMod m.val),(0:ZMod b.val))) F)
  unfold spanWeight Kernel.half
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [drift_apply,Equiv.coe_addRight,F,S,add_right_comm i (1,0) ((k:ZMod m.val),0),
    add_right_comm i (0,1) ((k:ZMod m.val),0)]

theorem layer_drift (k : ℤ) (x y : Flat.Layer n m b) :
    Strip.Flat.layer β n m b (drift n m b k x) (drift n m b k y) = Strip.Flat.layer β n m b x y := by
  have hv : Kernel.vertical (β : ℝ) (Angular.canonical n) (drift n m b k x) (drift n m b k y) =
      Kernel.vertical (β : ℝ) (Angular.canonical n) x y :=
    Equiv.prod_comp (Equiv.addRight ((k:ZMod m.val),(0:ZMod b.val)))
      (fun i => Kernel.bond (β : ℝ) (Angular.canonical n (x i)) (Angular.canonical n (y i)))
  have hx := spanWeight_drift β n m b k x
  have hy := spanWeight_drift β n m b k y
  unfold spanWeight at hx hy
  simp only [Strip.Flat.layer,Kernel.complexTransfer,Matrix.map_apply,Kernel.transfer,hx,hy,hv]

/-- Ordinary time transfer when the transverse coordinate advances
one site at each step. -/
def drifting : Matrix (Flat.Layer n m b) (Flat.Layer n m b) ℂ :=
  Matrix.of fun x y => Strip.Flat.layer β n m b x (drift n m b 1 y)

theorem drifting_apply (x y : Flat.Layer n m b) :
    drifting β n m b x y = Strip.Flat.layer β n m b x (drift n m b 1 y) := rfl

theorem drifting_step (x y : Flat.Layer n m b) (k : ℤ) :
    drifting β n m b x y = Strip.Flat.layer β n m b (drift n m b k x) (drift n m b (k+1) y) := by
  rw [drifting_apply,← drift_add,layer_drift]

/-- Moving each layer back to its fixed origin changes the observable
and leaves a unitary permutation at the final endpoint. -/
theorem drifting_openPath (h : ℕ) (f : (Fin (h+1) → Flat.Layer n m b) → ℂ) :
    Chess.openPath (drifting β n m b) h f =
      Chess.openPath (Strip.Flat.layer β n m b) h (fun z => f (fun i => drift n m b (-(i.val : ℤ)) (z i))) *
        driftPerm n m b (h : ℤ) := by
  ext x y
  rw [mul_driftPerm_apply, Chess.openPath_apply, Chess.openPath_apply]
  let e : (Fin (h+1) → Flat.Layer n m b) ≃ (Fin (h+1) → Flat.Layer n m b) :=
    Equiv.piCongrRight fun i => drift n m b (i.val : ℤ)
  refine Fintype.sum_equiv e _ _ fun p => ?_
  have hr : p (Fin.last h) = y ↔
      drift n m b (h : ℤ) (p (Fin.last h)) = drift n m b (h : ℤ) y :=
    (drift n m b (h : ℤ)).injective.eq_iff.symm
  simp only [e, Equiv.piCongrRight_apply, Pi.map_apply, Fin.val_zero, Nat.cast_zero, drift_zero,
    Fin.val_last, ← hr, Fin.val_castSucc, Fin.val_succ, Nat.cast_succ, ← drifting_step,
    drift_add, neg_add_cancel]

theorem drifting_open_norm (h : ℕ) (f : (Fin (h+1) → Flat.Layer n m b) → ℂ) :
    ‖Chess.openPath (drifting β n m b) h f‖ =
      ‖Chess.openPath (Strip.Flat.layer β n m b) h (fun z => f (fun i => drift n m b (-(i.val : ℤ)) (z i)))‖ := by
  rw [drifting_openPath]
  exact CStarRing.norm_mul_mem_unitary _ (driftPerm_unitary n m b (h : ℤ))

theorem drifting_power (r : ℕ) :
    drifting β n m b ^ r = Strip.Flat.layer β n m b ^ r * driftPerm n m b (r : ℤ) := by
  have hK (x y : Flat.Layer n m b) : Strip.Flat.layer β n m b x y ≠ 0 :=
    Kernel.complexTransfer_ne_zero (β : ℝ) (Angular.canonical n) _ _ x y
  have hQ (x y : Flat.Layer n m b) : drifting β n m b x y ≠ 0 :=
    hK x (drift n m b 1 y)
  rw [← Chess.openPath_blank (drifting β n m b) r hQ, drifting_openPath]
  change Chess.openPath (Strip.Flat.layer β n m b) r (fun _ => 1) * driftPerm n m b (r : ℤ) = _
  rw [Chess.openPath_blank _ _ hK]

theorem drifting_power_trace (r : ℕ) (Z : Matrix (Flat.Layer n m b) (Flat.Layer n m b) ℂ) :
    ‖(drifting β n m b ^ r * Z).trace‖ ≤ (Strip.Flat.layer β n m b ^ r).trace.re * ‖Z‖ := by
  rw [drifting_power, mul_assoc]
  calc
    _ ≤ (Strip.Flat.layer β n m b ^ r).trace.re * ‖driftPerm n m b (r : ℤ) * Z‖ :=
      trace_pow_mul_norm_le (Strip.Flat.layer_pos β n m b) r _
    _ = _ := by rw [CStarRing.norm_mem_unitary_mul Z (driftPerm_unitary n m b (r : ℤ))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt
end
