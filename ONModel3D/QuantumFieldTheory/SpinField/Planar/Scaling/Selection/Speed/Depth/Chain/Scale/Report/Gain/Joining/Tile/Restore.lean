module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile.Fiber

/-! Replace the central cell by the target cell. All the grades
already read at the center are retained, as is the complete exterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group grid)
open Meet.Reading (project)
open Critical.Cut (box_subset)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical

namespace Tile

variable {A B U Θ : Type} {m r n R R' : ℕ}

open Draw (Tape Task Cell)
open Trial (Joint)
open Trace (conditional)
variable {Ω E C : Type} {s p l : ℕ} [Fintype Ω] [Fintype Θ] [Fintype C] [Nonempty C]
    {W : Tape Ω Θ A B C E s m R} {J : Joint Ω Θ A B R' R} {c : ℝ}

omit [Fintype Ω] [Fintype Θ] [Fintype C] [Nonempty C] in
theorem key_iff (W : Tape Ω Θ A B C E s m R) (p l : ℕ) (t : Θ)
    (e : Task s R) (z x : Ω) :
    W.key p l t e z = W.key p l t e x ↔ z ∈ W.key p l t e x := by
  constructor
  · intro h
    rw [← h]
    exact fun _ _ => ⟨rfl,fun _ _ => rfl,fun _ => rfl⟩
  intro h
  apply Set.ext
  intro w
  constructor
  · exact fun hw k hk => ⟨(hw k hk).1.trans (h k hk).1,
      fun j hj => ((hw k hk).2.1 j hj).trans ((h k hk).2.1 j hj),
      fun he => ((hw k hk).2.2 he).trans ((h k hk).2.2 he)⟩
  exact fun hw k hk => ⟨(hw k hk).1.trans (h k hk).1.symm,
    fun j hj => ((hw k hk).2.1 j hj).trans ((h k hk).2.1 j hj).symm,
    fun he => ((hw k hk).2.2 he).trans ((h k hk).2.2 he).symm⟩

omit [Fintype Ω] [Fintype Θ] [Fintype C] [Nonempty C] in
theorem restore {t : Θ} {e : Task s R} {x y z : Ω}
    (he : W.key p l t e y = W.key p l t e x) (hx : W.cell e.2 z = W.cell e.2 x)
    (hy : ∀ k, k ≠ e.2 → W.cell k z = W.cell k y) :
    W.key p l t e z = W.key p l t e x ∧ W.value e z = W.value e x := by
  refine ⟨(key_iff ..).mpr ?_,congrArg (W.grade e.1) hx⟩
  intro k hk
  by_cases hi : k = e.2
  · subst k
    simp only [Tape.known,Tape.top,Tape.value,hx,implies_true,and_self]
  simpa only [Tape.known,Tape.top,Tape.value,hy k hi] using (key_iff ..).mp he k hk

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
