module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Step.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Source

/-! Undo all compressed color insertions in a fixed monomial.
Every enlarged site has clearance for the entire remaining tuple,
regardless of which other sites have already been reduced. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Step

open Network Network.Flow Finset
open Slot (Mass Room SpectralWindow)
open Report (Active Mode site colors)
open Place (reading)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ}
    {u Δ σ : ℝ} {m : ℕ}
    (S : Report.Step F u Δ σ m A Θ) (s : Active m S.r) (j : Fin s.val.card → Mode A)
    (Y : A → Mass F u)

def bundle (E : Finset (Fin s.val.card)) (i : Fin s.val.card) :=
  S.combined S.op.base Y (level S s j E i) (j i)

theorem bundle_zero (i : Fin s.val.card) :
    S.combined S.op.base Y 0 (j i) = raw S.mark Y (j i) := by
  cases j i with
  | inl c => rw [S.combined_zero,raw_color]
  | inr a => rw [S.combined_letter,raw_letter]

theorem bundle_insert (E : Finset (Fin s.val.card)) (i : Fin s.val.card) :
    bundle S s j Y (insert i E) = Function.update (bundle S s j Y E) i
      (S.combined S.op.base Y (level S s j (insert i E) i) (j i)) := by
  funext l
  by_cases hl : l = i
  · subst l; rw [Function.update_self]; rfl
  rw [Function.update_of_ne hl,bundle,bundle,unchanged S s j E hl]

variable {η : Wide} {o : F.Tables} {γ : ℝ} {h : Room F u η γ}
    (hR : 1 ≤ S.clearance)
    (hi : Place.Invariant F (value F.cost F.period_pos o η.width))
    (hr : Place.Substitute h o S.op)
    (hy : Mark.Orbit.project (colors S.mark Y) = colors S.mark Y)
    (l : ℕ) {O : Family} (hO : Mark.Book.Remote F O)

include hR hi hr hy hO

theorem adjacent (E : Finset (Fin s.val.card)) (i : Fin s.val.card) (hj : i ∉ E) :
    reading h o l O (stage S s j (insert i E)) (bundle S s j Y (insert i E)) =
      reading h o l O (stage S s j E) (bundle S s j Y E) := by
  rw [bundle_insert]
  by_cases hz : level S s j (insert i E) i = 0
  · rw [trivial_stage S s j hj hz,hz]
    have hh : S.combined S.op.base Y 0 (j i) = bundle S s j Y E i := by
      rw [bundle,inactive S s j hj]
    rw [hh,Function.update_eq_self]
  obtain ⟨c,hc⟩ := active_color S s j E hz
  have hh : colors S.mark Y c = bundle S s j Y E i := by
    rw [bundle,inactive S s j hj,hc,S.combined_zero]
  have ht := Place.change h o l hO hi (opened S s j hR (insert i E) hz) (aligned S s j hj)
    hr (bundle S s j Y E) _ hy c
  rw [hh,Function.update_eq_self] at ht
  rw [hc,S.combined_color _ _ hz]
  exact ht

theorem telescope :
    reading h o l O (S.layout s j) (fun i => S.combined S.op.base Y (S.depth s j i) (j i)) =
      reading h o l O (layout S s) (fun i => raw S.mark Y (j i)) := by
  have ht (E : Finset (Fin s.val.card)) :
      reading h o l O (stage S s j E) (bundle S s j Y E) =
        reading h o l O (layout S s) (fun i => raw S.mark Y (j i)) := by
    induction E using Finset.induction_on with
    | empty =>
      rw [empty_stage]
      exact congrArg (reading h o l O (layout S s)) (funext fun i => by
        rw [bundle,empty_level,bundle_zero])
    | @insert i E hj ih =>
      exact (adjacent S s j Y hR hi hr hy l hO E i hj).trans ih
  have he := ht univ
  rw [all_stage] at he
  refine Eq.trans ?_ he
  exact congrArg (reading h o l O (S.layout s j)) (funext fun i => by rw [bundle,all_level])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Step
end
