module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Test

/-! The empty exterior recovers the unrestricted cylinder test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Network Network.Flow
open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open MvPowerSeries
open Slot (Mass point)
open Initial (Tested)

theorem empty_join (w : Family) : join Placement.empty w = w := by
  have hh {m l : ℕ} {x : Fin m → Item} {y : Fin l → Item} (e : m = l)
      (he : ∀ i, x (Fin.cast e.symm i) = y i) : HEq x y := by
    subst l
    exact heq_of_eq (funext he)
  refine Sigma.ext (Nat.zero_add w.1) (hh (Nat.zero_add w.1) fun i => ?_)
  have he : Fin.cast (Nat.zero_add w.1).symm i = Fin.natAdd 0 i :=
    Fin.ext (Nat.zero_add i.val).symm
  change Fin.append (Fin.elim0 : Fin 0 → Item) w.2 (Fin.cast (Nat.zero_add w.1).symm i) = w.2 i
  rw [he]
  exact Fin.append_right _ _ _

variable {κ ι : Type} {F : Network.Flow.Frame κ} {u : ℝ}

theorem exterior_empty (F : Network.Flow.Frame κ) (u : ℝ) : Exterior F u Placement.empty :=
  let hw := Placement.valid_empty F u
  ⟨⟨hw.1,hw.2.1⟩,fun i => Fin.elim0 i⟩

variable (hA : 1 ≤ F.protect) (hu : u < 1/2) (η : Wide) (o : F.Tables)

theorem pairing_empty :
    Slot.pairing hA hu η Placement.empty o = Cylinder.read hA hu η o := by
  funext x
  have ht : Tested (Slot.pairing hA hu η Placement.empty o x) := ⟨_,fun _ => rfl⟩
  have hs : Tested (Cylinder.read hA hu η o x) := ⟨_,fun _ => rfl⟩
  exact ContinuousLinearMap.ext (congrFun (ht.ext_point η hs fun w => by
    rw [Slot.pairing_point,Cylinder.read_point,empty_join]))

variable {n M : ℕ} [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ}
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)

theorem read_empty {y : (ι → ℝ) → Table.Map F.Tone} (hy : AnalyticAt ℝ y 0)
    (v : Values n (Mass F u)) :
    pair (exteriorRead hn ψ hA hu η o y Placement.empty) v =
      Local.read v (Local.openTest hn ψ hA hu η o y) := by
  rw [Local.read_open hn ψ hA hu η o hy,exteriorRead,pairing_empty]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
