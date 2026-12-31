module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Aperture.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Path

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Glue
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Diagonal

/-! Close four thermal half paths without changing the phases of their marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect

open Matrix
open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Lower.Duality
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Pressure.Thermal.Joint (state Compatible ports)
open scoped Classical Kronecker Matrix.Norms.L2Operator

variable (β : Length.Band)

set_option synthInstance.maxSize 1024

namespace Side

open Equator.Loop.Time.Lower.Duality.Side (diagonal_real real_star pulse)

variable {X : Type} [Fintype X] (d : Double X) (n : ℕ)
    {m l L : ℕ}

def piece (U : Spins d n) (a b : ℕ) (x : Fin l → d.Signs n 1) :
    Matrix (d.Tables n) (d.Tables n) ℂ :=
  Quarter.part (doubledCap (capMatrix β d n)) (flagged (sliceMatrix β d n)) x
    (fun i => bondPair β d n U a b i.val)

private theorem close_faces :
    flagged (sliceMatrix β d n) none =
      doubledCap (capMatrix β d n) * doubledCap (capMatrix β d n) := by
  rw [core_eq,cap_eq,diagonal_real,diagonal_real,diagonal_mul_diagonal]
  simp only [coreWeight,pow_two,Complex.ofReal_mul]

private theorem series_eq (w : Fin m → d.Signs n 1)
    (V : Fin m → d.Tables n → d.Tables n → ℂ) :
    (Quarter.series (flagged (sliceMatrix β d n)) w
      (fun i => Matrix.of fun u v => (base β d n u v : ℂ) * V i u v)).trace = cycle β d n w V := by
  have he (i : Fin m) :
      flagged (sliceMatrix β d n) (w i) * (Matrix.of fun u v => (base β d n u v : ℂ) * V i u v) =
      Matrix.of (fun u v => ((coreWeight β d n (w i) u * base β d n u v : ℝ) : ℂ) * V i u v) := by
    rw [core_eq,diagonal_real]
    ext u v
    rw [diagonal_mul,Matrix.of_apply,Matrix.of_apply,Complex.ofReal_mul,mul_assoc]
  simp only [Quarter.series,he,cycle]

/-- At a seam the two open weights supply a single ordinary diagonal.
The four marks survive the closing operation with their original phases. -/
theorem piece_trace (read : d.SpinTable n → d.SpinTable n → ℂ)
    (hl : l+1 = 2*L) (h : m = l+1+(l+1)+(l+1+(l+1)))
    {j r s t : ℤ} (hj : j.natAbs < L) (hr : r.natAbs < L)
    (hs : s.natAbs < L) (ht : t.natAbs < L) (x y z w : Fin l → d.Signs n 1) :
    let U := loaded β d n read
    (piece β d n U (early L j) (early L r) x *
      (piece β d n Uᵀ (late L j) (late L r) y)ᵀ *
      (piece β d n Uᵀ (late L s) (late L t) z).map (starRingEnd ℂ) *
      (piece β d n U (early L s) (early L t) w)ᴴ).trace =
      cycle β d n (Quarter.masks h none x y z w) (fun i => pulse d n read L j r s t i.val) := by
  intro U
  let P := doubledCap (capMatrix β d n)
  let D := flagged (sliceMatrix β d n)
  have hp : Pᵀ = P := by rw [show P = _ from cap_eq β d n,diagonal_real,diagonal_transpose]
  have hp' : P.map (starRingEnd ℂ) = P := by rw [show P = _ from cap_eq β d n,real_star]
  have hd (a) : (D a)ᵀ = D a := by rw [show D a = _ from core_eq β d n a,
    diagonal_real,diagonal_transpose]
  have hd' (a) : (D a).map (starRingEnd ℂ) = D a := by
    rw [show D a = _ from core_eq β d n a,real_star]
  refine (Quarter.join h P D none hp hp' hd hd' (close_faces β d n) x y z w
    (fun i => bondPair β d n U (early L j) (early L r) i.val)
    (fun i => bondPair β d n Uᵀ (late L j) (late L r) i.val)
    (fun i => bondPair β d n Uᵀ (late L s) (late L t) i.val)
    (fun i => bondPair β d n U (early L s) (early L t) i.val)).trans ?_
  have hs' := pulse_sequence β d n read hl h hj hr hs ht
  dsimp only [U] at hs' ⊢
  rw [hs']
  exact series_eq β d n _ _

end Side

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect
end
