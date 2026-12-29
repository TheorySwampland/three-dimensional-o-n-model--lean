module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Assemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Relabel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Price

/-! The two open words and their matched overlap give the three thermal
partition functions, including after a common relabeling of the active words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint

open Balance.Heat.Board
open Scaling.Equator.Loop.Time.Light.Slab
open _root_.Matrix
open scoped Classical

set_option synthInstance.maxSize 1024

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]
    {d : Double X} {e : Double Y} {f : Fin 2 → Z → Z} {E : d.Site ⊕ e.Site ≃ Z}
    {γ : ∀ j, d.Cut j ≃ e.Cut j}

theorem Compatible.trace_open (h : Compatible d e f E γ)
    (n L g : ℕ) (t : ℕ+) (ht : t.val = 2*L+2*g) :
    let u := (γ 1).arrowCongr (Equiv.refl (Angular.Bits n))
    let v := (γ 0).arrowCongr (Equiv.refl (Angular.Bits n))
    (openMat (d.layer n) L g *
      ((openMat (e.layer n) L g).submatrix (rowEquiv L u) (colEquiv L g u v))ᵀ).trace =
        Thermal.Matrix.Z n t (f 0) (f 1) := by
  dsimp only
  rw [← openMat_relabel]
  change (openMat (d.layer n) L g * (openMat (e.layer n ∘ ports n γ) L g)ᵀ).trace = _
  have hB (x : d.Ports n 1 × d.Ports n 0) : ((e.layer n ∘ ports n γ) x).IsHermitian :=
    e.layer_hermitian n (ports n γ x)
  calc
    _ = ((mix (d.layer n) (e.layer n ∘ ports n γ))^(2*L+2*g)).trace :=
      trace_openMat (d.layer n) (e.layer n ∘ ports n γ) L g
        (mix_isHermitian (d.layer_hermitian n) hB)
    _ = _ := by rw [← ht]; exact h.layer_trace n t

set_option maxHeartbeats 800000 in
theorem Compatible.trace_labels {I : Type} [Fintype I]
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
  intro u v A B
  refine ⟨?_,?_,?_⟩
  · dsimp only [A]
    rw [trace_cross_relabel]
    exact d.trace_active n L g t ht
  · dsimp only [B]
    rw [trace_cross_relabel]
    exact e.trace_active n L g t ht
  · let C := (openMat (e.layer n) L g).submatrix (rowEquiv L u) (colEquiv L g u v)
    have hB : B = C.submatrix (i.prodCongr i) (Equiv.refl _) := by
      ext m a
      exact congrArg (fun y => openMat (e.layer n) L g y (colEquiv L g u v a))
        (Equiv.congr_fun hio m).symm
    rw [hB]
    dsimp only [A]
    exact (trace_cross_relabel (i.prodCongr i) (Equiv.refl _) (openMat (d.layer n) L g) C).trans
      (h.trace_open n L g t ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint
end
