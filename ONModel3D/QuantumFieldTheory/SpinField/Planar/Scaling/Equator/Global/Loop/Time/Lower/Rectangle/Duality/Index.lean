module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Close
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Channel.Loop

/-! Identify an active half-panel with a single ordered interval between its caps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Matrix
open Recovery.Plane.Balance.Heat.Board

/-- Interleave the middle active and idle labels and append the two time collars. -/
def flatten (I K R : Type) (b k : ℕ) {P : Type} (e : P ≃ (Fin b → I)) :
    (P × Idle I K R b k) ≃ (R × (Fin (k+b+k) → I × K) × R) := by
  let Gap := Fin k → I × K
  let Middle := P × (Fin b → K)
  let regroup : (P × Idle I K R b k) ≃ (R × (Gap × Middle × Gap) × R) :=
    { toFun := fun z => (z.2.1,(z.2.2.1,(z.1,z.2.2.2.1),z.2.2.2.2.1),z.2.2.2.2.2)
      invFun := fun z => (z.2.1.2.1.1,z.1,z.2.1.1,z.2.1.2.1.2,z.2.1.2.2,z.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let middle : Middle ≃ (Fin b → I × K) := (Equiv.prodCongr e (Equiv.refl _)).trans
    (Equiv.arrowProdEquivProdArrow (Fin b) (fun _ => I) (fun _ => K)).symm
  let concatenate : Gap × Middle × Gap ≃ (Fin (k+b+k) → I × K) :=
    (Equiv.prodCongr (Equiv.refl Gap) (Equiv.prodCongr middle (Equiv.refl Gap))).trans
      ((Equiv.prodAssoc Gap (Fin b → I × K) Gap).symm.trans
        ((Equiv.prodCongr (Fin.appendEquiv k b) (Equiv.refl Gap)).trans
          (Fin.appendEquiv (k+b) k)))
  exact regroup.trans (Equiv.prodCongr (Equiv.refl R)
    (Equiv.prodCongr concatenate (Equiv.refl R)))

theorem flatten_apply (I K R : Type) (b k : ℕ) {P : Type} (e : P ≃ (Fin b → I))
    (z : P × Idle I K R b k) :
    flatten I K R b k e z =
      (z.2.1,Fin.append (Fin.append z.2.2.1 (fun i => (e z.1 i,z.2.2.2.1 i))) z.2.2.2.2.1,
        z.2.2.2.2.2) :=
  rfl

theorem flatten_half {I J K P R : Type} [Fintype J] [DecidableEq J]
    (A : I × K → Matrix J J ℝ) (cap : R → Matrix J J ℝ)
    (b k : ℕ) (e : P ≃ (Fin b → I)) (z : P × Idle I K R b k) :
    half A cap b k e z =
      let x := flatten I K R b k e z
      cap x.1 * Time.interval A (k+b+k) x.2.1 * (cap x.2.2)ᵀ := by
  simp only [flatten_apply,half,Time.interval_append,mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
