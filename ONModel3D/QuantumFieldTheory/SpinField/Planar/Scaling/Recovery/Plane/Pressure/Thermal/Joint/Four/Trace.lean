module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Four.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Whole

/-! At every angular resolution the two physical open words have squared
norms given by the two doubles and overlap given by the original torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Four

open Balance.Heat.Board Balance.Heat.Board.Pillow
open Thermal.Pillow (alternate four gluing)
open Scaling.Equator.Loop.Time.Light.Slab
open _root_.Matrix
open scoped Classical

set_option synthInstance.maxSize 1024

section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]
    {d : Double X} {e : Double Y} {f : Fin 2 → Z → Z} {E : d.Site ⊕ e.Site ≃ Z}
    {γ : ∀ j, d.Cut j ≃ e.Cut j}

private theorem labels [dx : DecidableEq X] [dy : DecidableEq Y] {I : Type} [Fintype I]
    (h : Compatible d e f E γ) (n L g : ℕ) (t : ℕ+) (ht : t.val = 2*L+2*g)
    (i : I ≃ (Fin L → d.Ports n 1)) (o : I ≃ (Fin L → e.Ports n 1))
    (hio : (i.prodCongr i).trans (rowEquiv L ((γ 1).arrowCongr (Equiv.refl (Angular.Bits n)))) =
      o.prodCongr o) :
    let u := (γ 1).arrowCongr (Equiv.refl (Angular.Bits n))
    let v := (γ 0).arrowCongr (Equiv.refl (Angular.Bits n))
    let A := (openMat (d.layer n) L g).submatrix (i.prodCongr i) (Equiv.refl _)
    let B := (openMat (e.layer n) L g).submatrix (o.prodCongr o) (colEquiv L g u v)
    (A*Aᵀ).trace = Thermal.Matrix.Z n t (d.step 0) (d.step 1) ∧
      (B*Bᵀ).trace = Thermal.Matrix.Z n t (e.step 0) (e.step 1) ∧
      (A*Bᵀ).trace = Thermal.Matrix.Z n t (f 0) (f 1) := by
  rw [show dx = Classical.typeDecidableEq X from Subsingleton.elim _ _,
    show dy = Classical.typeDecidableEq Y from Subsingleton.elim _ _]
  exact h.trace_labels n L g t ht i o hio

end

set_option maxHeartbeats 800000 in
theorem traces (d a b c : ℕ+) (L g n : ℕ) (t : ℕ+) (ht : t.val = 2*L+2*g) :
    let A := inner d a b c L g n
    let B := outer d a b c L g n
    let i := gluing (alternate d a) (alternate b c) four
    let o := gluing (alternate d a) (alternate b c) fourᶜ
    (A*Aᵀ).trace = Thermal.Matrix.Z n t (i.step 0) (i.step 1) ∧
    (B*Bᵀ).trace = Thermal.Matrix.Z n t (o.step 0) (o.step 1) ∧
    (A*Bᵀ).trace = Flat.Z n t (2*d+2*a) (2*b+2*c) := by
  have h := compatible (alternate d a) (alternate b c) (A := four) (B := fourᶜ)
    (fun _ => Finset.mem_compl)
  obtain ⟨hi,ho,hf⟩ := labels h n L g t ht (innerLabels d a b c L n)
    (outerLabels d a b c L n) (four_labels d a b c L n)
  refine ⟨hi,ho,hf.trans ?_⟩
  rw [whole_Z,length_alternate,length_alternate]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Four
end
