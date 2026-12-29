module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Square.Cross

/-! The paired cut matrices for inactive and active times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Matrix
open scoped Kronecker

variable {I K J : Type*}

/-- Pair both copies of an endpoint or an inactive cut along their common label. -/
def doubledCap [Fintype I] [Fintype K] (C : I × K → Matrix J J ℂ) :
    Matrix (J × J) (J × J) ℂ :=
  ∑ r, C r ⊗ₖ (C r).map (starRingEnd ℂ)

/-- At an active cut, only the idle component is shared between the copies. -/
def flagged [Fintype I] [Fintype K] (D : I × K → Matrix J J ℂ) :
    Option (I × I) → Matrix (J × J) (J × J) ℂ
  | none => doubledCap D
  | some (i,j) => ∑ r, D (i,r) ⊗ₖ (D (j,r)).map (starRingEnd ℂ)

/-- The middle active word is flanked by two collars with no active label. -/
def stamps {b : ℕ} (k : ℕ) (x y : Fin b → I) : Fin (k+b+k) → Option (I × I) :=
  Fin.append (Fin.append (fun _ : Fin k => none) (fun t => some (x t,y t)))
    (fun _ : Fin k => none)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
