module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Path
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Glue
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Diagonal

/-! The four open face products give one cycle with four marked bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Matrix
open Recovery.Plane.Balance.Heat.Board
open scoped Classical Kronecker Matrix.Norms.L2Operator

namespace Side

variable {X : Type} [Fintype X] (d : Double X) (n : ℕ)
    {m l L : ℕ}

def piece (U : Spins d n) (a b : ℕ) (x : Fin l → d.Signs n 1) :
    Matrix (d.Tables n) (d.Tables n) ℂ :=
  Quarter.part (doubledCap (capMatrix d n)) (flagged (sliceMatrix d n)) x
    (fun i => bondPair d n U a b i.val)

private theorem close_faces :
    flagged (sliceMatrix d n) none =
      doubledCap (capMatrix d n) * doubledCap (capMatrix d n) := by
  rw [core_eq,cap_eq,diagonal_real,diagonal_real,diagonal_mul_diagonal]
  simp only [coreWeight,pow_two,Complex.ofReal_mul]

private theorem series_eq (w : Fin m → d.Signs n 1)
    (V : Fin m → d.Tables n → d.Tables n → ℂ) :
    (Quarter.series (flagged (sliceMatrix d n)) w
      (fun i => Matrix.of fun u v => (base d n u v : ℂ) * V i u v)).trace = cycle d n w V := by
  have he (i : Fin m) :
      flagged (sliceMatrix d n) (w i) * (Matrix.of fun u v => (base d n u v : ℂ) * V i u v) =
      Matrix.of (fun u v => ((coreWeight d n (w i) u * base d n u v : ℝ) : ℂ) * V i u v) := by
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
    let U := loaded d n read
    (piece d n U (early L j) (early L r) x *
      (piece d n Uᵀ (late L j) (late L r) y)ᵀ *
      (piece d n Uᵀ (late L s) (late L t) z).map (starRingEnd ℂ) *
      (piece d n U (early L s) (early L t) w)ᴴ).trace =
      cycle d n (Quarter.masks h none x y z w) (fun i => pulse d n read L j r s t i.val) := by
  intro U
  let P := doubledCap (capMatrix d n)
  let D := flagged (sliceMatrix d n)
  have hp : Pᵀ = P := by rw [show P = _ from cap_eq d n,diagonal_real,diagonal_transpose]
  have hp' : P.map (starRingEnd ℂ) = P := by rw [show P = _ from cap_eq d n,real_star]
  have hd (a) : (D a)ᵀ = D a := by rw [show D a = _ from core_eq d n a,
    diagonal_real,diagonal_transpose]
  have hd' (a) : (D a).map (starRingEnd ℂ) = D a := by
    rw [show D a = _ from core_eq d n a,real_star]
  refine (Quarter.join h P D none hp hp' hd hd' (close_faces d n) x y z w
    (fun i => bondPair d n U (early L j) (early L r) i.val)
    (fun i => bondPair d n Uᵀ (late L j) (late L r) i.val)
    (fun i => bondPair d n Uᵀ (late L s) (late L t) i.val)
    (fun i => bondPair d n U (early L s) (early L t) i.val)).trans ?_
  have hs' := pulse_sequence d n read hl h hj hr hs ht
  dsimp only [U] at hs' ⊢
  rw [hs']
  exact series_eq d n _ _

end Side

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
