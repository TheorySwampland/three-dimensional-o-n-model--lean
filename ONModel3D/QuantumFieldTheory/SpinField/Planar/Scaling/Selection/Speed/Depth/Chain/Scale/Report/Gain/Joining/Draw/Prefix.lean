module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Sequence

/-! Short histories retain the starting report, every previous
grade and exactly the earlier sites of the present grade. They
are equivalence classes, so equality can be tested cell by cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical

variable {Ω Θ U V C E : Type} {s m R R' p l L L' n : ℕ}
    {W : Tape Ω Θ U V C E s m R} {t : Θ}
variable {e : Task s R} {x z u : Ω} {k : Cell R}

namespace Tape

theorem known_iff : W.known p t e k x z ↔ W.top x k = W.top z k ∧
    ∀ a : Fin s, W.past p t e (a,k) → W.value (a,k) x = W.value (a,k) z := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨h₁,fun a ha => ?_⟩
    rcases ha with h|⟨h,h'⟩
    · exact h₂ _ h
    change a = e.1 at h
    subst a
    exact h₃ h'
  rintro ⟨h₁,h₂⟩
  exact ⟨h₁,fun _ h => h₂ _ (.inl h),fun h => h₂ _ (.inr ⟨rfl,h⟩)⟩

theorem known_of_cell (he : W.cell k x = W.cell k z) : W.known p t e k x z :=
  known_iff.mpr ⟨congrArg W.letter he,fun a _ => congrArg (W.grade a) he⟩

theorem known.symm (h : W.known p t e k x z) : W.known p t e k z x := by
  obtain ⟨h₁,h₂⟩ := known_iff.mp h
  exact known_iff.mpr ⟨h₁.symm,fun a ha => (h₂ a ha).symm⟩

theorem known.trans (h : W.known p t e k x z) (h' : W.known p t e k z u) :
    W.known p t e k x u := by
  obtain ⟨h₁,h₂⟩ := known_iff.mp h
  obtain ⟨h₁',h₂'⟩ := known_iff.mp h'
  exact known_iff.mpr ⟨h₁.trans h₁',fun a ha => (h₂ a ha).trans (h₂' a ha)⟩

theorem key_eq : W.key p l t e x = W.key p l t e z ↔
    ∀ k : Cell R, k.val ∈ Trace.window l e.2.val → W.known p t e k x z := by
  constructor
  · intro h
    have hx : x ∈ W.key p l t e x := fun _ _ => known_of_cell rfl
    rw [h] at hx
    exact hx
  intro h
  ext u
  exact ⟨fun hu k hk => known.trans (hu k hk) (h k hk),
    fun hu k hk => known.trans (hu k hk) (h k hk).symm⟩

end Tape

namespace Sequence

variable {r : Sequence s R n}

theorem Compatible.restrict (h : r.Compatible W p l t) (j : Fin n)
    (he : (r.process W p l t).key j.val x = (r.process W p l t).key j.val z) :
    W.key p l t (r.task j) x = W.key p l t (r.task j) z := by
  obtain ⟨hy,_,ha⟩ := r.key_eq.mp he
  refine Tape.key_eq.mpr fun k hk => Tape.known_iff.mpr ⟨congrFun hy k,?_⟩
  exact fun a h' => ha _ ((h j (a,k) hk).mpr h')

theorem Compatible.regular (h : r.Compatible W p l t) (hw : W.Complete) :
    (r.process W p l t).Regular := by
  refine ⟨fun j _ _ he => h.restrict j he,?_,?_⟩
  · intro j x z he
    let i := (r.task j).2
    change W.key p l t (r.task j) x = W.key p l t (r.task j) z at he
    have hz := Tape.known_iff.mp (Tape.key_eq.mp he i (Trace.window_self _ _))
    obtain ⟨w,h₁,h₂,h₃⟩ := hw.patch x z i
    refine ⟨w,r.key_eq.mpr ⟨?_,h₁,?_⟩,congrArg (W.grade (r.task j).1) h₂⟩
    · funext k
      by_cases hk : k = i
      · subst k
        exact (congrArg W.letter h₂).trans hz.1.symm
      exact congrArg W.letter (h₃ k hk)
    rintro ⟨a,k⟩ ha
    by_cases hk : k = i
    · subst k
      have hp := (h j (a,i) (Trace.window_self _ _)).mp ha
      exact (congrArg (W.grade a) h₂).trans (hz.2 a hp).symm
    exact congrArg (W.grade a) (h₃ k hk)
  intro x z he
  obtain ⟨hy,hx,hg⟩ := r.key_eq.mp he
  exact hw.unique x z hx fun k => hw.recover _ _ (congrFun hy k)
    fun a => hg (a,k) (fun i _ => i.isLt)

end Sequence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
