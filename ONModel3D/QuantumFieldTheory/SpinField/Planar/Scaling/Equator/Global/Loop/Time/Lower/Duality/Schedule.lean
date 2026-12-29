module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Slit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Index

/-! Transport every idle label across a physical slit without changing time order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Matrix
open scoped Kronecker

variable {I K I' K' P : Type} (a : I ≃ I') (b : K ≃ K') (l k : ℕ)

abbrev Rest (I K : Type) (l k : ℕ) := Idle I K (I × K) l k

def changeIdle : Rest I K l k ≃ Rest I' K' l k :=
  let c := a.prodCongr b
  let d := (Equiv.refl (Fin k)).arrowCongr c
  c.prodCongr (d.prodCongr (((Equiv.refl (Fin l)).arrowCongr b).prodCongr (d.prodCongr c)))

def schedule (I K : Type) (l k : ℕ) (f : P ≃ (Fin l → I)) :=
  flatten I K (I × K) l k f

/-- Relabel the idle letters of a half path while preserving the two active
words and all time coordinates. -/
theorem change_schedule (f : P ≃ (Fin l → I)) (g : P ≃ (Fin l → I'))
    (he : ∀ p i, g p i = a (f p i)) (z : P × Rest I K l k) :
    schedule I' K' l k g ((Equiv.refl P).prodCongr (changeIdle a b l k) z) =
    relabel (a.prodCongr b) (a.prodCongr b) (k+l+k) (schedule I K l k f z) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  change Fin.append
    (Fin.append (fun j => a.prodCongr b (z.2.2.1 j))
      (fun j => (g z.1 j, b (z.2.2.2.1 j))))
    (fun j => a.prodCongr b (z.2.2.2.2.1 j)) i =
    a.prodCongr b (Fin.append
      (Fin.append z.2.2.1 (fun j => (f z.1 j,z.2.2.2.1 j))) z.2.2.2.2.1 i)
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Fin.append_left]
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left, Fin.append_left]
    | right i =>
      rw [Fin.append_right, Fin.append_right]
      exact Prod.ext (he _ _) rfl
  | right i => rw [Fin.append_right,Fin.append_right]

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
