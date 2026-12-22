module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Mark.Assignment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Definition

/-! Project the visit choices to physical sites. The two recorded
indices determine their visited site uniquely. Restricting the set
of sites later does not resample either index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Mark

open Trail
open scoped Classical

variable {I : Type} [DecidableEq I] [Fintype I]
  {t u : List I} {q : I → Choice} {x : I}

def first (q : I → Choice) (x : I) := ((q x).getD (0,0)).1
def second (q : I → Choice) (x : I) := ((q x).getD (0,0)).2

omit [DecidableEq I] [Fintype I] in
theorem specified (h : q x ≠ none) : q x = some (first q x,second q x) := by
  unfold first second
  cases he : q x with
  | none => contradiction
  | some p => rfl

theorem at_visit (hq : q ∈ outcomes t u) (hx : q x ≠ none) :
    first q x ∈ positions x t ∧ second q x ∈ positions x u := by
  have h := Fintype.mem_piFinset.mp hq x
  rw [specified hx] at h
  exact mem_choices.mp h

def marked (loc : I ↪ Site) (q : I → Choice) : Finset Site :=
  (Finset.univ.filter (fun x => q x ≠ none)).image loc

omit [DecidableEq I] in
theorem mem_marked (loc : I ↪ Site) (q : I → Choice) (x : I) :
    loc x ∈ marked loc q ↔ q x ≠ none := by
  simp [marked,loc.injective.eq_iff]

def lift (loc : I ↪ Site) (f : I → ℕ) : Site → ℕ := Function.extend loc f (fun _ => 0)

omit [DecidableEq I] [Fintype I] in
@[simp] theorem lift_apply (loc : I ↪ Site) (f : I → ℕ) (x : I) :
    lift loc f (loc x) = f x := loc.injective.extend_apply _ _ _

private theorem unique_index (loc : I ↪ Site) {f : I → ℕ}
    (h : ∀ x, q x ≠ none → f x ∈ positions x t) :
    Set.InjOn (lift loc f) ↑(marked loc q) := by
  intro a ha b hb he
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  rw [lift_apply,lift_apply] at he
  exact congrArg loc (position_unique (h x (Finset.mem_filter.mp hx).2)
    (he.symm ▸ h y (Finset.mem_filter.mp hy).2))

def report (loc : I ↪ Site) (e : Fin 4 → Site) (t u : List I) (q : I → Choice) : Sample where
  marks := if q ∈ outcomes t u then marked loc q else ∅
  first := lift loc (first q)
  second := lift loc (second q)
  endpt := e
  inj₁ := by
    split
    · rename_i hq
      exact unique_index (t := t) loc fun _ hx => (at_visit hq hx).1
    · simp
  inj₂ := by
    split
    · rename_i hq
      exact unique_index (t := u) loc fun _ hx => (at_visit hq hx).2
    · simp

theorem report_mem (loc : I ↪ Site) (e : Fin 4 → Site) (hq : q ∈ outcomes t u) (x : I) :
    loc x ∈ (report loc e t u q).marks ↔ q x ≠ none := by
  simp only [report,ite_eq_left hq,mem_marked]

def observe (loc : I ↪ Site) (e : Fin 4 → Site) (n : I → ℕ) (F : Sample → ℝ)
    (t u : List I) : ℝ := average n t u (fun q => F (report loc e t u q))

theorem observe_visit (loc : I ↪ Site) (e : Fin 4 → Site) (n : I → ℕ) (x : I)
    (t u : List I) :
    observe loc e n (visit (loc x)) t u = chance (n x) * ((t.count x:ℝ) * u.count x) := by
  rw [observe,← average_hit]
  exact average_congr n fun q hq => by simp only [visit,report_mem loc e hq]

theorem observe_mono (loc : I ↪ Site) (e : Fin 4 → Site) {n : I → ℕ}
    (h : Fits n t u) {F G : Sample → ℝ} (hfg : F ≤ G) :
    observe loc e n F t u ≤ observe loc e n G t u :=
  average_mono h fun _ _ => hfg _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Mark
end
