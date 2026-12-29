module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Axis
import Mathlib.Tactic.FinCases

/-! The two temporal gluings have the double-period and the
independent-copy Haar log partitions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal

theorem Matrix.period_eq_network {X : Type} (L : ℕ+) (f g : X → X) :
    period (fun t : ZMod L.val => t+1) f g = Matrix.network L f g := by
  have h : (period (fun t : ZMod L.val => t+1) f g).stop = (Matrix.network L f g).stop := by
    funext e
    obtain ⟨p,j⟩ := e
    fin_cases j <;> rfl
  exact congrArg (Network.mk Prod.fst) h

namespace Clock

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Switching sheets at the seam produces the fully coupled network
of twice the temporal period. -/
theorem value_true (L : ℕ+) (f g : X → X) :
    (period (next L true) f g).value Finset.univ =
      (Matrix.network (2*L) f g).value Finset.univ := by
  let v := (twistedEquiv L).prodCongr (Equiv.refl X)
  let e := v.prodCongr (Equiv.refl (Fin 3))
  apply congrArg Real.log (Network.partition_congr _ _ v e (fun _ => rfl) ?_)
  rintro ⟨⟨t,x⟩,j⟩
  fin_cases j
  · exact Prod.ext (twistedEquiv_next L t) rfl
  · rfl
  · rfl

private def siteCopies (L : ℕ+) (X : Type) :
    ((Bool × ZMod L.val) × X) ≃ Σ _ : Bool, Matrix.Vertex L X where
  toFun x := ⟨x.1.1,(x.1.2,x.2)⟩
  invFun x := ((x.1,x.2.1),x.2.2)
  left_inv := fun ⟨⟨_,_⟩,_⟩ => rfl
  right_inv := fun ⟨_,⟨_,_⟩⟩ => rfl

private def edgeCopies (L : ℕ+) (X : Type) :
    (((Bool × ZMod L.val) × X) × Fin 3) ≃ Σ _ : Bool, Matrix.Edge L X where
  toFun e := ⟨e.1.1.1,((e.1.1.2,e.1.2),e.2)⟩
  invFun e := (((e.1,e.2.1.1),e.2.1.2),e.2.2)
  left_inv := fun ⟨⟨⟨_,_⟩,_⟩,_⟩ => rfl
  right_inv := fun ⟨_,⟨⟨_,_⟩,_⟩⟩ => rfl

/-- Retaining the sheet at the seam gives two independent copies
of the original Haar network. -/
theorem value_false (L : ℕ+) (f g : X → X) :
    (period (next L false) f g).value Finset.univ =
      2 * (Matrix.network L f g).value Finset.univ := by
  have he := Network.value_sigma_congr (period (next L false) f g)
    (fun _ : Bool => Matrix.network L f g) (siteCopies L X) (edgeCopies L X)
    (fun _ => rfl) (ht := ?_)
  · rw [he,Fintype.sum_bool,two_mul]
  · rintro ⟨⟨⟨b,t⟩,x⟩,j⟩
    fin_cases j
    · change (⟨(next L false (b,t)).1,((next L false (b,t)).2,x)⟩ :
        Σ _ : Bool, Matrix.Vertex L X) = ⟨b,(t+1,x)⟩
      simp only [next,Bool.xor_false,ite_self]
    · rfl
    · rfl

end Clock

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal
end
