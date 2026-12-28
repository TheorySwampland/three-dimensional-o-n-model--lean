module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Last
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Run the true-wall replacement over all levels. Each error is
weighted by the survival probability, and the terminal comparison uses the
completed magnetic sample on all blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset MeasureTheory Scale UniqueCFT.Entropy StatisticalMechanics
open Trial.Magnetic (Entry old fresh)

variable {ν : State} {R : ℕ} {N J : ℝ} (t : Grid ν R N) {U : Finset Site}
    {H : Finset Entry → ℝ} {P : Finset Label} {D : Finset Entry}
    {c : Site} {e : ℕ → ℝ} {G : t.Ω U → ℕ → Set (t.Stops U)}

def spend (U : Finset Site) (e : ℕ → ℝ) :=
  ∑ i ∈ range t.f, ((t.B U).card:ℝ) * t.survival i * e i

def failure (U : Finset Site) (G : t.Ω U → ℕ → Set (t.Stops U)) :=
  ∫ ω, ∑ i ∈ range t.f, (t.exits U).real (G ω i)ᶜ ∂(t.law U).toMeasure

theorem iterate (ω : t.Ω U) (hs : Submodular H)
    (hu : U ⊆ move c (box (2*R))) (hj : 0 ≤ J)
    (he : ∀ i < t.f, 0 ≤ e i) (hg : ∀ i < t.f, t.Adapted i (G ω i))
    (hc : ∀ i < t.f, t.Local ω i (G ω i) H (old P) D (e i))
    (hb : ∀ i ≤ t.f, ∀ z, t.value ω H (old P) D i z ∈ Set.Icc 0 J) :
    cmi H (old P) D (old (truth (t.A U ω))) ≤
      (∫ z, cmi H (old P) D (fresh (t.complete U ω z)) ∂t.exits U) +
      ((∑ i ∈ range t.f, (t.exits U).real (G ω i)ᶜ) + 343*N^(-epsilon t.α)) * J +
      t.spend U e := by
  have hw (n : ℕ) (hn : n ≤ t.f) : cmi H (old P) D (old (truth (t.A U ω))) ≤
      (∫ z, t.value ω H (old P) D n z ∂t.exits U) +
      (∑ i ∈ range n, (t.exits U).real (G ω i)ᶜ) * J +
      ∑ i ∈ range n, ((t.B U).card:ℝ) * t.survival i * e i := by
    induction n with
    | zero => simp [value,t.stage_zero]
    | succ i ih =>
      have h := t.level ω hn (hg i hn) (he i hn) (hc i hn)
        (fun z => (hb i (Nat.le_of_succ_le hn) z).2) (fun z => (hb _ hn z).1)
      rw [sum_range_succ,sum_range_succ]
      linarith only [h,ih (Nat.le_of_succ_le hn)]
  have h := t.terminal ω hs hu hj (fun z => (hb t.f le_rfl z).2)
  unfold spend
  linarith only [h,hw t.f le_rfl]

theorem aggregate (hs : Submodular H) (hu : U ⊆ move c (box (2*R))) (hj : 0 ≤ J)
    (he : ∀ i < t.f, 0 ≤ e i) (hg : ∀ ω i, i < t.f → t.Adapted i (G ω i))
    (hc : ∀ ω i, i < t.f → t.Local ω i (G ω i) H (old P) D (e i))
    (hb : ∀ ω : t.Ω U, ∀ i ≤ t.f, ∀ z, t.value ω H (old P) D i z ∈ Set.Icc 0 J) :
    (∫ ω, cmi H (old P) D (old (truth (t.A U ω))) ∂(t.law U).toMeasure) ≤
      (∫ ω, ∫ z, cmi H (old P) D (fresh (t.complete U ω z))
        ∂t.exits U ∂(t.law U).toMeasure) +
      (t.failure U G + 343*N^(-epsilon t.α)) * J + t.spend U e := by
  have h := integral_mono (μ := (t.law U).toMeasure) Integrable.of_finite Integrable.of_finite
    (fun ω => t.iterate ω hs hu hj he (hg ω) (hc ω) (hb ω))
  rw [integral_add .of_finite .of_finite,integral_add .of_finite .of_finite,
    integral_mul_const,integral_add .of_finite .of_finite] at h
  simpa only [integral_const,probReal_univ,one_smul] using! h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
