module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Rank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Conditional

/-! Every larger prefix projects to the local prefix. The annular
test still applies when the larger observation stops at a finite
radius or reaches the boundary of the table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Finset Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Trial (Joint)
open Draw (Tape Cell)
open Real (exp log)
open scoped Classical

open Draw (Task)
variable {Ω Θ A B C E : Type} {m s R R' j l n : ℕ}
    {t : Θ} {e : Task s R} {x z : Ω}
    {W : Tape Ω Θ A B C E s m R}

def history (W : Tape Ω Θ A B C E s m R) (j l n : ℕ) (t : Θ) (e : Task s R)
    (x : Ω) := (W.key j n t e x, W.key j l t e x)

theorem history_eq (hn : l ≤ n) : history W j l n t e x = history W j l n t e z ↔
    W.key j n t e x = W.key j n t e z :=
  ⟨fun h => congrArg Prod.fst h,fun h =>
    Prod.ext h (Tape.key_eq.mpr fun k hk => Tape.key_eq.mp h k (Draw.wider hk hn))⟩

theorem prefix_test (W : Tape Ω Θ A B C E s m R) (j l n : ℕ) (t : Θ) (e : Task s R) :
    (W.ports j t e).Test (Trace.window 0 e.2.val) (Trace.window l e.2.val)
      (history W j l n t e) (W.value e) Prod.snd := by
  refine ⟨?_,?_,?_,?_⟩
  · exact fun x z he => congrArg (W.grade e.1)
      ((he _ (Trace.window_self 0 e.2.val)).1 e.2.property)
  · intro x z he i hi hi'
    change W.key j l t e x = W.key j l t e z at he
    exact Tape.key_eq.mp he ⟨i,hi'⟩ (mem_sdiff.mp hi).1
  · intro x z hi hv
    change W.key j l t e x = W.key j l t e z
    refine Tape.key_eq.mpr fun k hk => ?_
    by_cases h₁ : k.val ∈ Trace.window 0 e.2.val
    · exact Tape.known_of_cell ((hi _ h₁).1 k.property)
    exact hv _ (mem_sdiff.mpr ⟨hk,h₁⟩) k.property
  intro x z he hv
  change W.key j l t e x = W.key j l t e z at he
  refine Prod.ext (Tape.key_eq.mpr fun k _ => ?_) he
  by_cases hk : k.val ∈ Trace.window l e.2.val
  · exact Tape.key_eq.mp he k hk
  exact Tape.known_of_cell ((hv _ hk).1 k.property)

variable [Fintype Ω] [Fintype Θ] {J : Joint Ω Θ A B R' R}

theorem history_rate (W : Tape Ω Θ A B C E s m R) (J : Joint Ω Θ A B R' R)
    (j l n : ℕ) (hn : l ≤ n) (t : Θ) (e : Task s R) (x : Ω) :
    Trace.conditional univ J.Q.mass (history W j l n t e) (W.value e)
      (history W j l n t e x) (W.value e x) = W.rate J j n t e x := by
  unfold Tape.rate Trace.conditional
  refine congrArg₂ (· / ·) (Draw.mass_congr J.Q fun y => ?_)
    (Draw.mass_congr J.Q fun _ => history_eq hn)
  simp only [Trace.joint,Prod.mk.injEq,history_eq hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
