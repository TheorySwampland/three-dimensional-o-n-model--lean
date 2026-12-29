module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Whole.Equiv
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Layer

/-! Finite angular partitions of the whole tiled section equal the flat
rectangular-torus partitions at every grid depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint

open Scaling.Equator.Loop.Time.Light.Slab

variable {N : ℕ+}

theorem whole_Z (n : ℕ) (L : ℕ+) (W H : ZMod N.val → ℕ+) :
    Matrix.Z n L ((whole W H).step 0) ((whole W H).step 1) =
      Flat.Z n L (length W) (length H) := by
  let X := Cell (fullShape W H)
  let Y := Flat.Section (length W) (length H)
  let g := whole W H
  let e : X ≃ Y := wholeEquiv W H
  let E : (ZMod L.val → X → Angular.Bits n) ≃ (ZMod L.val → Y → Angular.Bits n) :=
    Equiv.arrowCongr (Equiv.refl _) (Equiv.arrowCongr e (Equiv.refl _))
  rw [← Flat.trace_re n L (length W) (length H)]
  change Matrix.Z n L (g.step 0) (g.step 1) =
    Matrix.Z (X := Y) n L (·+(1,0)) (·+(0,1))
  rw [Matrix.Z_eq_average, Matrix.Z_eq_average, Fintype.card_congr E]
  apply congrArg (fun z : ℝ => (Fintype.card (ZMod L.val → Y → Angular.Bits n) : ℝ)⁻¹ * z)
  refine Fintype.sum_equiv E _ _ fun u => ?_
  unfold Matrix.bondWeight
  refine Finset.prod_congr rfl fun t _ => ?_
  refine Fintype.prod_equiv e _ _ fun x => ?_
  have hE (s : ZMod L.val) (y : Y) : E u s y = u s (e.symm y) := rfl
  have h₀ : e (g.step 0 x) = e x + (1,0) := whole_step W H 0 x
  have h₁ : e (g.step 1 x) = e x + (0,1) := whole_step W H 1 x
  simp only [hE, ← h₀, ← h₁, e.symm_apply_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint
end
