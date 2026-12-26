module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage.Decision

/-! When all sites enter, split at a fixed fraction of the magnetization
or use the direct lower cutoff on the quadratic observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage

open Moderate Scan Precise
open Moderate.Variance (Tame tame_look tame_const)
open QuantumFieldTheory.SpinField.Critical.Charge (spinProj)
open scoped Classical

variable {N : ℕ+} {a b c : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  {hab : a ≠ b} {H : (Vertex T → Spin N) → ℝ} {P : Plan T R} {j : Fin R}

open Sweep (avg_add avg_mono avg_const_mul avg_const)

variable {M U z : ℝ} {F w : Table T R N}

variable [Nonempty T]

theorem Observation.split (o : Observation hab H P j c) (test : P.byTwo j = false)
    (hM : 2*z ≤ M) (hz : 0 < z) :
    avg H P (penalty hab H P j) ≤
      1 + 1/z^2 + 1/P.lower j ^ 2 * avg H P (tail hab H P j (dev hab H P j M) z) := by
  let w := tail hab H P j (dev hab H P j M) z
  have hw := tail_weight o.cont (signal_dev hab o.cont P j M) z
  have ht (x ω) : Tame (fun σ => 1/P.lower j ^ 2 * w x ω σ) :=
    (weight_tame hw x ω).const_mul _
  have h₁ (_ : T) (_ : Tape T R) : Tame fun _ : Vertex T → Spin N => 1 + 1/z^2 :=
    tame_const _
  rw [← avg_const_mul, ← avg_const P o.cont (1 + 1/z^2), ← avg_add P o.cont h₁ ht]
  apply avg_mono o.cont o.valid o.tame_penalty (fun x ω => (h₁ x ω).add (ht x ω))
  intro x ω σ
  have hp := o.valid.2.2 j
  have hn := mul_nonneg (by positivity : 0 ≤ 1/P.lower j ^ 2) (hw.nonneg x ω σ)
  unfold penalty
  split
  · rename_i hs
    obtain ⟨he, hl⟩ := (accept_X hab H test x ω σ).mp hs
    have ha := (o.point x ω σ).2.2.1
    rcases le_or_gt z (X hab H P j x ω σ) with hx | hx
    · exact (add_le_add le_rfl (quotient hz hx ha)).trans (le_add_of_nonneg_right hn)
    · have hd : z ≤ dev hab H P j M x ω σ := by
        unfold dev
        exact (show z ≤ -(X hab H P j x ω σ - M) by linarith).trans (neg_le_abs _)
      unfold w
      rw [tail, ite_eq_left hd, entrance, ite_eq_left he, mul_one]
      linarith only [quotient hp hl ha, show 0 ≤ 1/z^2 by positivity]
  · exact add_nonneg (by positivity) hn

theorem Moments.harmonic (m : Moments hab H P j c M U) (test : P.byTwo j = true) :
    avg H P (penalty hab H P j) ≤ 1 + (2*M^2 + 2*U) / P.lower j := by
  let f : Table T R N := fun x ω σ => entrance hab H P j x ω σ * dev hab H P j M x ω σ ^ 2
  have he := entry_weight hab m.cont P j
  have hd := signal_dev hab m.cont P j M
  have tf (x ω) : Tame (f x ω) := tame_mul (weight_tame he x ω) (hd.tame x ω).sq
  have hf : avg H P f ≤ U := by
    refine (m.first _ he le_rfl).trans ?_
    exact mul_le_of_le_one_right m.nonneg
      (Real.sqrt_le_one.mpr (weight_le m.cont m.valid he))
  have hp := m.valid.2.2 j
  have hprice : avg H P (penalty hab H P j) ≤
      (1 + 2*M^2 / P.lower j) + (2 / P.lower j) * avg H P f := by
    have ht (x ω) := (tf x ω).const_mul (2 / P.lower j)
    have h₁ (_ : T) (_ : Tape T R) :
        Tame fun _ : Vertex T → Spin N => 1 + 2*M^2 / P.lower j := tame_const _
    rw [← avg_const_mul, ← avg_const P m.cont (1 + 2*M^2 / P.lower j),
      ← avg_add P m.cont h₁ ht]
    apply avg_mono m.cont m.valid m.toObservation.tame_penalty
      (fun x ω => (h₁ x ω).add (ht x ω))
    intro x ω σ
    unfold penalty
    split
    · rename_i hs
      obtain ⟨hen, ha⟩ := (accept_A hab H test x ω σ).mp hs
      have hx : X hab H P j x ω σ ^ 2 ≤ 2*M^2 + 2*f x ω σ := by
        rw [show f x ω σ = (X hab H P j x ω σ - M)^2 by
          simp only [f, entrance, ite_eq_left hen, dev, one_mul, sq_abs]]
        nlinarith only [sq_nonneg (X hab H P j x ω σ - 2*M)]
      refine (add_le_add le_rfl (div_le_div₀ (by linarith [sq_nonneg (X hab H P j x ω σ)])
        hx hp ha)).trans_eq ?_
      ring
    · have hf' : 0 ≤ f x ω σ := mul_nonneg (he.nonneg _ _ _) (sq_nonneg _)
      positivity
  refine hprice.trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 2 / P.lower j))).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage
end
