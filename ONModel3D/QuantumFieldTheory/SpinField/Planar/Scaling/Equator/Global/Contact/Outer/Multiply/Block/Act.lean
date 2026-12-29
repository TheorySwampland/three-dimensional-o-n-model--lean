module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Space

/-! Acting on the plane amplitude with the controlled insertion reduces to
real matrix action at fixed ring and spectator coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Matrix

open Loop.Time.Light

variable {X U I Y : Type} [Fintype X] [Fintype U] [Fintype I] [Fintype Y]
    [DecidableEq X] [DecidableEq U] [DecidableEq I] [DecidableEq Y]

theorem controlledClamp_action_sq (m : U → X → ℝ) (a : X × U → I)
    (r : ℝ) (p : Matrix (X × U) Y ℝ) :
    let ψ := Wave.embed (p.map fun z => (Real.sqrt z : ℂ))
    ‖ψ - Wave.rows Y (controlledClamp m a r) ψ‖ ^ 2 =
      ∑ u, ∑ y, ∑ x,
        (Real.sqrt (p (x,u) y) -
          (Clamp.clamp (m u) (fun v => a (v,u)) r *ᵥ (fun v => Real.sqrt (p (v,u) y))) x) ^ 2 := by
  let A := p.map fun z => (Real.sqrt z : ℂ)
  have happ (x : X) (u : U) (y : Y) :
      (controlledClamp m a r * A) (x,u) y =
        ((Clamp.clamp (m u) (fun v => a (v,u)) r *ᵥ (fun v => Real.sqrt (p (v,u) y))) x : ℂ) := by
    simp only [controlledClamp,Matrix.mul_apply,Fintype.sum_prod_type,controlled_apply,
      A,Matrix.map_apply,Matrix.mulVec_apply_eq_sum,
      Complex.ofReal_sum,Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [ite_mul]
  change ‖Wave.embed A - Wave.rows Y (controlledClamp m a r) (Wave.embed A)‖ ^ 2 = _
  rw [Wave.rows_embed,EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [PiLp.sub_apply,Wave.embed,happ,A,Matrix.map_apply,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
