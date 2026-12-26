module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Budget
import Mathlib.Tactic

/-! From the information bound for an independent reading to the uniform
high-frequency estimate after any adaptive thinning of that reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

open Information
open Record (lattice readings continuous_dyadicAction)
open Precise (Config History posterior record)
open Variance (Tame)
variable {β s h p C D ε : ℝ} {k R : ℕ}
local notation "Λ" => DyadicTorus k
local notation "V" => (Fintype.card (DyadicTorus k) : ℝ)

private theorem small_field (hp : 0 < p) (hp' : p ≤ 1/8) (hs : 0 ≤ s) (hs' : s ≤ p)
    (hh : 0 < h) (hh' : h ≤ p) : (s+h)^2 ≤ Real.sqrt p := by
  have h1 := pow_le_pow_left₀ (add_nonneg hs hh.le) (add_le_add hs' hh') 2
  exact (h1.trans (by nlinarith only [hp, hp'] : (p+p)^2 ≤ p)).trans
    (Real.le_sqrt_of_sq_le (by nlinarith only [hp, hp']))

theorem estimate_of_information (hab : a ≠ b) (hβ : 0 < β) (hε : 0 < ε)
    (hD : 0 < D) (hi : InformationBound hab β D) :
    ∃ C : ℝ, 0 < C ∧ Estimate hab β ε C := by
  obtain ⟨A, hA, hreg⟩ := Record.exists_regular hab hβ
  let C := price N A
  have hC : 0 < C := price_pos N hA
  have hC' := coefficient_pos hC hD ε
  refine ⟨coefficient C D ε, hC', ?_⟩
  intro k s h p R hs hs' hh hh' hp hp' hr hR hR' Q hQ H
  have hH : Continuous H := continuous_dyadicAction β a b k s h
  let n := (Fintype.card (DyadicTorus k) : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  rcases le_total (1 / 8) p with hl | hl
  · refine ⟨fun _ _ => 4*n, fun _ => Variance.tame_const _, fun _ _ => by positivity, ?_,
      fun ω σ => ?_⟩
    · exact (chance_const hH p (4*n)).le.trans (large_bound hn hC hD hp hp' hε hR hl)
    · intro I _ P hP
      exact Bound.mono (crude hab hH hR (Q ω σ) σ)
        (mul_nonneg hC'.le (sq_nonneg _)) le_rfl P hP
  have hν := hreg k s h hs (hs'.trans hp') hh (hh'.trans hp')
  have hscale := amp_bound hR hν (Record.coordinate_mem hab b)
  let B := freshGroup (lattice β a b k s h) (Compare.continuous_coordinate b) hscale
  let d (ω : DyadicTorus k → Bool) (σ : Config (DyadicTorus k) N) :=
    B.entropy (posterior hab hH (Q ω) σ)
  have hd (ω) : Tame (d ω) := Precise.entropy_tame hab hH B (hQ ω).2.1
  have hd' (ω σ) : 0 ≤ d ω σ := B.entropy_nonneg _
  have he := (expected_entropy_le hab hH B hQ hp.le hp').trans
    (hi k h s p R hs (hs'.trans hp') hh (hh'.trans hp') hp hp' hr
      (small_field hp hl hs hs' hh hh') hscale)
  refine ⟨expense R p C d, expense_tame hd R p C, expense_nonneg hd' R hp hC, ?_,
    fun ω σ => ?_⟩
  · exact (mean_expense hH hd R p C).le.trans (small_bound hn hC hD hp hp' hε hR hR' he)
  intro I _ P hP
  exact Bound.mono (pointwise hab hp hp' hs hs' hh hh' hR hA hν ((hQ ω).2.2 σ) σ)
    (mul_le_mul_of_nonneg_right (level_le_coefficient hC hD ε) (sq_nonneg _)) le_rfl P hP

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
