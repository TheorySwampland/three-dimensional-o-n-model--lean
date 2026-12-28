module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! From the actual two-point exchange equation to the finite-interval
identity. The chart on the right is chosen independently. Its value is
compared on the common central curvature interval only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange

open Curvature Real Set Function

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {F O : Set X} {m : X → ℝ}
  {b : ℝ → ℝ} {t₀ B ν : ℝ}

/-- Local data from a chart. There is no integrated estimate on the
difference between two readings among these hypotheses. -/
structure Motion (A : Chart Y F O m) (w : Cutoff) (s : Signal Y F b t₀ B)
    (hs : FixedShift Y F) (hν : 0 < ν) where
  C : ℝ
  N : ℝ
  diff : ℝ → ℝ → ℕ → ℝ → ℝ → ℝ
  nonneg : 0 ≤ C
  reference : A.C ≤ C
  measurable : ∀ z : Sample, Sample.Valid (A.correction w s hs hν) z → N ≤ z.depth →
    Measurable (uncurry (diff z.L z.R z.j))
  estimate : ∀ z : Sample, Sample.Valid (A.correction w s hs hν) z → N ≤ z.depth →
    ∀ t ∈ Ioc (0 : ℝ) 1,
      let x := A.γ * scale A.β z.L z.R z.j
      Raw C x (Sample.size (A.correction w s hs hν) z ^ 2) (exp (-(4 * x)))
        (diff z.L z.R z.j t)
  motion : ∀ z : Sample, Sample.Valid (A.correction w s hs hν) z → N ≤ z.depth →
    let x := A.γ * scale A.β z.L z.R z.j
    let y := A.γ * scale A.β z.L z.R (z.j + 1 : ℕ)
    let next := A.profile z.L z.R (z.j + 1)
    ∃ H V P Q, Equation x C H V P Q (diff z.L z.R z.j) ∧
      H 0 = A.profile z.L z.R z.j ∧ Controlled C x (H 1) ∧
      ContinuousOn next (band y) ∧
      ∀ r ∈ band (x / 2), |H 1 r - next r| ≤ C * exp (-x)

variable {A : Chart Y F O m} {w : Cutoff} {s : Signal Y F b t₀ B}
  {hs : FixedShift Y F} {hν : 0 < ν}

namespace Motion

def threshold (h : Motion A w s hs hν) : ℝ :=
  max h.N (max A.D (late (A.correction w s hs hν) A.rate).choose)

/-- The exponent of the integrated residual is independent of the
exponential rate used to normalize the divergence. -/
theorem exchange (h : Motion A w s hs hν) (z : Sample)
    (hz : Sample.Valid (A.correction w s hs hν) z) (hn : h.threshold ≤ z.depth) :
    |A.value w z.L z.R (z.j + 1) - A.value w z.L z.R z.j -
      w.average (A.γ * scale A.β z.L z.R z.j) (h.diff z.L z.R z.j)| ≤
      total w h.C * exp (-(A.γ / 8 * scale A.β z.L z.R z.j)) := by
  obtain ⟨hN, h'⟩ := max_le_iff.mp hn
  obtain ⟨hD, hlate⟩ := max_le_iff.mp h'
  obtain ⟨h₂, h₄⟩ := (late (A.correction w s hs hν) A.rate).choose_spec z hz hlate
  obtain ⟨H, V, P, Q, he, he₀, he₁, hc, hcmp⟩ := h.motion _ hz hN
  have hj := (le_min_iff.mp (le_min_iff.mp hD).2).1.trans
    (sub_le_sub_right (Nat.cast_le.mpr (Nat.le_succ z.j)) _)
  have hr := (le_min_iff.mp (le_min_iff.mp hD).2).2
  have hf := A.estimate _ _ hz.2.2.2.1 hz.2.2.2.2 _ hj hr
  have hu := he.visit w h₄ (next_window A.power A.rate h₂)
    he₁ (controlled_mono hf h.reference) hc hcmp
  rw [he₀] at hu
  rw [div_mul_eq_mul_div]
  exact hu

/-- The raw curvature error and the integrated error have distinct
rates. The latter includes the cost of the lower transition interval. -/
def identity (h : Motion A w s hs hν) :
    Identity (A.correction w s hs hν) w A.γ where
  δ := 4 * A.γ
  ε := A.γ / 8
  C := total w h.C
  N := h.threshold
  diff := h.diff
  rate := A.rate
  room := le_rfl
  decay := div_pos A.rate (by norm_num)
  comparison := h.nonneg.trans (total_ge w h.nonneg)
  measurable z hz hn := h.measurable _ hz (max_le_iff.mp hn).1
  estimate z hz hn t ht := by
    rw [mul_assoc]
    exact raw_mono (h.estimate z hz (max_le_iff.mp hn).1 t ht)
      (sq_nonneg _) (exp_pos _).le (total_ge w h.nonneg)
  exchange := h.exchange

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange
