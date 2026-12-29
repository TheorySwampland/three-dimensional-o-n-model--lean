module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Splice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Exchange

/-! An open physical layer and two column bounds control the price of the whole active time slab. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open _root_.Matrix
open Scaling.Equator.Loop.Time.Light.Slab
open Balance.Heat.Board.Pillow.Tile (even odd)
open Pressure.Thermal.Pillow (alternate)
open scoped Classical Kronecker

open Balance (reflected)
open Balance.Heat.Board.Time (interval slab active)
open Balance.Joint.Column
open Balance.Joint.Column.Layer (layer)
open scoped Matrix.Norms.L2Operator

variable {K U I J : Type} [Fintype K] [Fintype U] [Fintype I] [Fintype J]
    [DecidableEq K] [DecidableEq U] [DecidableEq I] [DecidableEq J]
    (n : ℕ) (d a y : ℕ+) (A : U × (K → Angular.Bits n) → Matrix I I ℝ)
    (B : U × (K → Angular.Bits n) → Matrix J J ℝ)

def Matched : Prop :=
  ∃ (O : Type) (_ : Fintype O) (τ : K ⊕ O ≃ Rim y)
    (σ : I × J ≃ (World d a y → Angular.Bits n)),
    ∀ p, crossLayer A B p =
      (opened n (fun j x => x + ![(1,0),(0,1)] j) (left d a y ∘ pin d y ∘ τ ∘ Sum.inl)
        (right d a y ∘ pin a y ∘ mate y ∘ τ ∘ Sum.inl) p).submatrix σ σ

theorem test (h : Matched n d a y A B)
    (hA : (reflected A).PosSemidef) (hB : (reflected B).PosSemidef)
    (L k r : ℕ) {u v w : ℝ}
    (hu : Rank (interval (layer n d y) L) u)
    (hv : Rank (interval (layer n a y) L) v)
    (hc : ∃ c : ℝ, 4 * ((reflected A)^k).trace^2 * ((reflected B)^k).trace^2 *
      ((u*u)*(v*v)) < c ∧ ‖reflected A‖^r * ‖reflected B‖^r * c^2 ≤ w) :
    ∃ W : Matrix (Fin L → U) (Fin L → U) ℝ, W.PosDef ∧
      Real.sqrt ((active A L (4*k+r) * (W ⊗ₖ W)).trace *
        (active B L (4*k+r) * (W ⊗ₖ W)⁻¹).trace) ≤ w := by
  obtain ⟨O,f,τ,σ,hσ⟩ := h
  let e := σ.trans (pack n d a y)
  let C := pairLayer (layer n d y) (leftFaces n y τ)
  let D := pairLayer (layer n a y) (rightFaces n y τ)
  have he (p) : crossLayer A B p = (crossLayer C D p).submatrix e e :=
    (hσ p).trans (congrArg (fun M => M.submatrix σ σ) (splice n d a y τ p))
  obtain ⟨c,hc,hcost⟩ := hc
  obtain ⟨J,hJ,hbound⟩ :=
    reciprocal e A B C D L he (hu.pair (leftFaces n y τ)) (hv.pair (rightFaces n y τ))
      hA hB k r hc
  exact ⟨J,hJ,hbound.trans hcost⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
