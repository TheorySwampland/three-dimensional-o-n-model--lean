module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Improve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed positive power for every input moment reaches
the last stage after finitely many improvements. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Filter Real Reference
open Residue.Sheet (Point)
open Meet (PositiveScale window)
open scoped Topology

variable {l : Filter ℕ} {w : ℕ → ℝ} {m k a : ℕ} {L κ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b : ℕ} {K : Channel b A} {u : Letters A} {p q : ℕ → ℤ → Letters A}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : Detector A X}

variable {τ σ : ℝ}

theorem Initial.start (h : Initial l w m p q τ)
    (hp : Track l w K u p κ) (hq : Track l w K u q κ) (hw : PositiveScale l w)
    (D : Detector A X) (hs : 0 < σ) (he : 2*σ ≤ τ) :
    Reaches l w m D p q σ := by
  intro k hk B hB
  refine ⟨4,le_rfl,?_⟩
  intro a₀ ha₀
  obtain ⟨C,hC,h₀⟩ := h k hk (B*2) (by positivity) a₀ ha₀
  refine ⟨C,hC,?_⟩
  intro L
  have hd := price_scale hp hq hw D m L
  filter_upwards [h₀ L,(radius hw m L).pos,hd.pos,hd.zero.eventually_le_const one_pos]
    with s hstep hH hD hD' hnear j hj
  have h₂ : s.2 ^ 2 ≤ price D p q s := le_add_of_nonneg_left (norm_nonneg _)
  refine (hstep hnear j ?_).trans (root hH hD hD' h₂ hs he)
  rw [mul_assoc]
  exact hj.trans (mul_le_mul_of_nonneg_left (time hH h₂) hB.le)

theorem Improve.descend (h : Improve l w m D p q) (h₀ : Initial l w m p q τ)
    (hp : Track l w K u p κ) (hq : Track l w K u q κ) (hw : PositiveScale l w)
    (j : ℕ) (hs : 0 < σ) (hs' : σ ≤ 3/4)
    (he : 2*σ*(3/4)^j ≤ τ) :
    Reaches l w m D p q σ := by
  induction j generalizing σ with
  | zero =>
    rw [pow_zero,mul_one] at he
    exact h₀.start hp hq hw D hs he
  | succ j ih =>
    apply h.raise hp hq hw hs hs'
    refine ih (by positivity) (by linarith only [hs']) ?_
    rw [pow_succ] at he
    exact le_trans (le_of_eq (by ring)) he

theorem Improve.reaches (h : Improve l w m D p q) (h₀ : Initial l w m p q τ)
    (hp : Track l w K u p κ) (hq : Track l w K u q κ) (hw : PositiveScale l w)
    (hτ : 0 < τ) :
    Reaches l w m D p q (3/4) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)
  have hu : Tendsto (fun j : ℕ => (2:ℝ)*(3/4)*(3/4)^j) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (2*(3/4))
  obtain ⟨j,hj⟩ := (hu.eventually_le_const hτ).exists
  exact h.descend h₀ hp hq hw j (by norm_num) le_rfl hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
