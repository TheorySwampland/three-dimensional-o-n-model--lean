module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace.Reflection

/-! The homogeneous twisted weight and the site reflections used on an even prism. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace

open MeasureTheory PhaseDiagram LeeYang
open Large.Spectrum (Mirror)
open scoped ComplexConjugate

open Large (twist uniform action prismMap)
open Large.Spectrum (step timeMirror len step_zero val_lt val_succ val_opposite)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T}

def weight (β : ℝ) (p : Site →+ T) (i j : Fin N) (t : ℝ) (σ : T → Spin N) : ℂ :=
  Complex.exp (twist Prod.fst (Large.target p) (fun _ => β) i j (fun e => t * uniform e) σ) *
    (Real.exp (action β p σ) : ℂ)

def Z (β : ℝ) (p : Site →+ T) (i j : Fin N) (t : ℝ) : ℝ :=
  (∫ σ, weight β p i j t σ ∂prior T N).re

/-- A site mirror leaves no direct edge to an image across the mirror. -/
def NoCross (R : Mirror p 0) : Prop := ∀ x, x + step p 0 ≠ R.map x

def HasMirrors (p : Site →+ T) : Prop :=
  ∀ x, ∃ R : Mirror p 0, NoCross R ∧ R.map x = x

omit [Fintype T] in
theorem hasMirrors_of_origin (R : Mirror p 0) (hR : NoCross R) (h0 : R.map 0 = 0) :
    HasMirrors p := by
  intro x
  let e := Equiv.subRight x
  have he : ∀ y i, e (y + step p i) = e y + step p (id i) := by
    intro y i
    change y + step p i - x = y - x + step p i
    abel
  refine ⟨Susceptibility.Turn.pull (d := 0) e id Function.injective_id he R, ?_, ?_⟩
  · intro y h
    change y + step p 0 = e.symm (R.map (e y)) at h
    have h' := congrArg e h
    rw [he, e.apply_symm_apply] at h'
    exact hR (e y) h'
  · change e.symm (R.map (e x)) = x
    have hx : e x = 0 := sub_self x
    rw [hx, h0, ← hx, e.symm_apply_apply]

theorem prism_hasMirrors {n M : ℕ} [NeZero n] (hn : Even n) :
    HasMirrors (prismMap n M) := by
  obtain ⟨k, hk⟩ := hn
  obtain ⟨m, rfl⟩ : ∃ m, n = len m := ⟨k - 1, by
    have h := NeZero.pos n
    unfold len
    omega⟩
  refine hasMirrors_of_origin (timeMirror m M) ?_ (by simp [timeMirror])
  intro x h
  rw [step_zero] at h
  have h1 := congrArg (fun z => (Prod.fst z).val) h
  change (x.1 + 1).val = (-x.1).val at h1
  have hx := val_lt x.1
  rw [val_succ, val_opposite] at h1
  split_ifs at h1 <;> omega

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace
end
