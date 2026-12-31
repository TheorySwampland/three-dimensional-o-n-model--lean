module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array.Test

/-! A reindexed reading with one root slot can be filled by a
second finite reading. Tests pull back separately in every leaf. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array

open Function
open scoped Classical

variable {I J K E : Type} {T : (E → ℝ) → Prop}
    (e : I ≃ J ⊕ Unit) (G : (K → E) → E)

def assemble (X : J → E) (z : E) (i : I) := (e i).elim X (fun _ => z)

def join (P : (I → E) → ℝ) (X : J ⊕ K → E) :=
  P (assemble e (X ∘ Sum.inl) (G (X ∘ Sum.inr)))

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

omit [DecidableEq K] in
theorem assemble_update (X : J → E) (z : E) (j : J) (x : E) :
    assemble e (update X j x) z = update (assemble e X z) (e.symm (.inl j)) x := by
  funext i
  obtain ⟨a,rfl⟩ := e.symm.surjective i
  cases a with
  | inl k =>
    by_cases h : k = j
    · subst k; simp [assemble]
    rw [update_of_ne (e.symm.injective.ne (by simpa using h))]
    simp [assemble,h]
  | inr k =>
    rw [update_of_ne (e.symm.injective.ne (by simp))]
    simp [assemble]

omit [DecidableEq J] [DecidableEq K] in
theorem assemble_root (X : J → E) (z y : E) :
    assemble e X z = update (assemble e X y) (e.symm (.inr ())) z := by
  funext i
  obtain ⟨a,rfl⟩ := e.symm.surjective i
  cases a with
  | inl j =>
    rw [update_of_ne (e.symm.injective.ne (by simp))]
    simp [assemble]
  | inr k => cases k; simp [assemble]

theorem tested_join {P : (I → E) → ℝ} (hp : Tested T P)
    (hg : ∀ t, T t → Tested T (t ∘ G)) : Tested T (join e G P) := by
  intro X i
  cases i with
  | inl j =>
    have h (x : E) : update X (.inl j) x ∘ Sum.inr = X ∘ Sum.inr (α := J) := by
      funext k; simp
    unfold join
    simp_rw [h,aligned Sum.inl_injective X j,assemble_update]
    exact hp _ _
  | inr k =>
    have h (x : E) : update X (.inr k) x ∘ Sum.inl = X ∘ Sum.inl (β := K) := by
      funext j; simp
    unfold join
    simp_rw [h,aligned Sum.inr_injective X k]
    let t := fun z => P (assemble e (X ∘ Sum.inl) z)
    have ht : T t := by
      have he : t = fun z => P (update (assemble e (X ∘ Sum.inl) (G (X ∘ Sum.inr)))
          (e.symm (.inr ())) z) := funext fun _ => congrArg P (assemble_root e _ _ _)
      rw [he]
      exact hp _ _
    exact hg t ht _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array
end
