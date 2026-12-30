module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Likelihoods on a record and the information left on its fibres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Meet.Prefix (collect values attained)
open scoped Classical

variable {X I J : Type} [Fintype X] {p q : Law X} {u : X → I} {v : X → J}
    {f g : X → ℝ} {k : ℕ} {M : ℝ}


open Meet.Taylor (logChange)

def score (p q : Law X) (u : X → I) (x : X) : ℝ :=
  Real.log (weight p u x / weight q u x)

def innovation (p q : Law X) (u : X → I) (x : X) : ℝ :=
  logChange p q x - score p q u x

theorem sees_score (p q : Law X) (u : X → I) : Sees u (score p q u) := by
  intro x y h
  rw [score,score,sees_weight p u h,sees_weight q u h]

theorem score_swap (p q : Law X) (u : X → I) (x : X) :
    score q p u x = -score p q u x := by
  rw [score,score,← inv_div,Real.log_inv]

theorem innovation_swap (p q : Law X) (u : X → I) (x : X) :
    innovation q p u x = -innovation p q u x := by
  rw [innovation,innovation,log_swap p q,score_swap p q]
  ring

theorem slice_log (p q : Law X) (u : X → I) (x : X) (z : ↥(fibre u x)) :
    logChange (slice p u x) (slice q u x) z = innovation p q u z.val := by
  have h := (mem_filter.mp z.property).2
  rw [innovation,sees_score p q u h]
  simp only [logChange,slice,score]
  rw [Real.log_div (div_pos (p.positive _) (weight_pos ..)).ne'
    (div_pos (q.positive _) (weight_pos ..)).ne',
    Real.log_div (p.positive _).ne' (weight_pos ..).ne',
    Real.log_div (q.positive _).ne' (weight_pos ..).ne',
    Real.log_div (p.positive _).ne' (q.positive _).ne',
    Real.log_div (weight_pos ..).ne' (weight_pos ..).ne']
  ring

theorem innovation_nonneg (p q : Law X) (u : X → I) (x : X) :
    0 ≤ expect p u (innovation p q u) x := by
  have h := entropy_nonneg (slice p u x) (slice q u x)
  rw [funext (slice_log p q u x)] at h
  exact h

theorem innovation_upper (p q : Law X) (u : X → I) (x : X) :
    expect p u (innovation p q u) x ≤ expect p u (fun y => innovation p q u y ^ 2) x +
      expect q u (fun y => innovation p q u y ^ 2) x := by
  have h := entropy_upper (slice p u x) (slice q u x)
  rw [funext (slice_log p q u x)] at h
  exact h

theorem innovation_error (p q : Law X) (u : X → I) (hf : ∀ x, |f x| ≤ M) (x : X) :
    |expect p u f x - expect q u f x - expect p u (fun y => f y * innovation p q u y) x| ≤
      M * expect p u (innovation p q u) x := by
  have h := entropy_error (slice p u x) (slice q u x) (f := fun z => f z.val) fun z => hf z.val
  rw [funext (slice_log p q u x)] at h
  exact h

theorem score_le (p q : Law X) (u : X → I) (x : X) :
    score p q u x ≤ expect p u (logChange p q) x := by
  have h := innovation_nonneg p q u x
  unfold innovation at h
  rw [expect_sub,expect_known p (sees_score ..)] at h
  exact sub_nonneg.mp h

theorem score_bound (u : X → I) (h : ∀ x, |logChange p q x| ≤ M) (x : X) :
    |score p q u x| ≤ M := by
  refine abs_le.mpr ⟨neg_le.mp ?_,(score_le p q u x).trans
    ((le_abs_self _).trans (expect_bound p u h x))⟩
  rw [← score_swap]
  refine (score_le q p u x).trans ((le_abs_self _).trans (expect_bound q u ?_ x))
  intro y
  rw [log_swap p q,abs_neg]
  exact h y

theorem innovation_bound (u : X → I) (h : ∀ x, |logChange p q x| ≤ M) (x : X) :
    |innovation p q u x| ≤ M + M :=
  (abs_sub _ _).trans (add_le_add (h x) (score_bound u h x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
