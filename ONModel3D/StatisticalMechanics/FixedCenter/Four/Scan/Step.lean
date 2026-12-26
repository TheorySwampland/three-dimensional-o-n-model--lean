module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan.Entry

/-! How undecided sites pass from one round to the next. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan

open Moderate Stage Precise LeeYang PhaseDiagram MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {a b c : Fin N} {β u s h : ℝ} {k R : ℕ}

variable {T : Type} [Fintype T] [DecidableEq T]
  (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (P : Plan T R)
open scoped Classical

omit [DecidableEq T] in
theorem atSite_lt {i j : Fin R} (x : T) : P.atSite i x < P.atSite j x ↔ i < j := by
  simp [Plan.atSite, Prod.Lex.toLex_lt_toLex]

theorem enter_iff (ω : Tape T R) (σ : Vertex T → Spin N) (i : Fin R) (x : T) :
    enter hab H P ω σ (P.atSite i x) ↔ ∀ j < i, ¬accept hab H P ω σ (P.atSite j x) := by
  constructor
  · exact fun g j hj => g _ ((atSite_lt P x).mpr hj) (by simp)
  · intro g k hk he
    rw [Plan.site_atSite] at he
    have hp : k = P.atSite (stage k) x := by rw [← he,Plan.atSite_site]
    exact hp.symm ▸ g (stage k) ((atSite_lt P x).mp (hp ▸ hk))

theorem enter_next (i j : Fin R) (h : i.val + 1 = j.val) (ω : Tape T R)
    (σ : Vertex T → Spin N) (x : T) :
    enter hab H P ω σ (P.atSite j x) ↔
      enter hab H P ω σ (P.atSite i x) ∧ ¬accept hab H P ω σ (P.atSite i x) := by
  rw [enter_iff, enter_iff]
  constructor
  · exact fun g => ⟨fun l hl => g l (by omega),g i (by omega)⟩
  · rintro ⟨g,hi⟩ l hl
    rcases show l < i ∨ l = i by omega with h' | rfl
    · exact g l h'
    · exact hi

theorem not_settled (P : Plan T (R+1)) (ω : Tape T (R+1)) (σ : Vertex T → Spin N) (x : T) :
    ¬settled hab H P ω σ x ↔
      enter hab H P ω σ (P.atSite (Fin.last R) x) ∧
      ¬accept hab H P ω σ (P.atSite (Fin.last R) x) := by
  rw [enter_iff]
  constructor
  · intro h
    have ha (j : Fin (R+1)) : ¬accept hab H P ω σ (P.atSite j x) :=
      fun hh => h ⟨P.atSite j x,by simp,hh⟩
    exact ⟨fun _ _ => ha _, ha _⟩
  · rintro ⟨g,hl⟩ ⟨i,he,ha⟩
    have hp : P.atSite (stage i) x = i := by rw [← he,Plan.atSite_site]
    rcases (Fin.le_last (stage i)).lt_or_eq with hi | hi
    · exact g _ hi (hp.symm ▸ ha)
    · rw [hi] at hp
      exact hl (hp.symm ▸ ha)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan
end
