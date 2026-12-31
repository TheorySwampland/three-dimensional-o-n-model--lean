module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Product
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Torque
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Size
import Mathlib.Tactic

/-! The second conditional derivative of the form. The two explicit
rotation terms are kept in their respective orientations until the
row and column estimates are applied. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form

open Finset MeasureTheory
open Sign (axis action)
open FixedCenter.Large.Sign (flip Blind)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h K : ℝ} {p : Site →+ T} {c : Fin N}
    {d : T → T → ℝ} {w : T → ℝ} {a : T → T → ℝ}
    {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]

theorem bound_dScore (hd : Regular d w) (ha : Budget μ (action β p h) K a)
    (hb : 0 ≤ β) (hh : |h| ≤ 1) (c : Fin N) (i j : T) :
    Bound μ (fun σ => cov (action β p h) σ (sample d w σ) (dScore β p h c i j σ))
      (8 * (diag i j * scale β + edge β p j i) * (49*K)) :=
  sample_near hd ha hb (dScore_reading hb hh p c i j)
    (add_nonneg (mul_nonneg (diag_le i j) (scale_nonneg hb)) (edge_nonneg hb p j i))

theorem bound_dDrift (hd : Regular d w) (μ : Measure (T → Spin N)) [IsProbabilityMeasure μ]
    (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N) (i j : T) :
    Bound μ (fun σ => mean (action β p h) σ (dDrift d w c i j σ))
      (5 * diag i j + 4 * |d j i|) := by
  have hl := diag_le i j
  refine Bound.of_abs μ (continuous_mean Sign.continuous_action fun ε => ?_) (by positivity)
    (fun σ => mean_abs _ σ (dDrift_le hd c i j σ))
  have hu := continuous_along d c j
  have hv := continuous_total (N := N) d w j ε
  unfold dDrift axis
  fun_prop

def entryCost (d : T → T → ℝ) (w : T → ℝ) (β K : ℝ) (p : Site →+ T) (a : T → T → ℝ)
    (i j : T) :=
  (22 * scale β + 16 * scale β ^ 2 * (49*K)) * wide p a i j +
    5 * diag i j + 4 * |d i j| +
    4 * scale β * (chain d (wide p a) i j + chain d (wide p a) j i) +
    8 * (diag i j * scale β + edge β p i j) * (49*K) +
    6 * (scale β * scale β) * bridge (size d w) (wide p a) i j

theorem bound_entry (hd : Regular d w) (ha : Budget μ (action β p h) K a) (hb : 0 ≤ β)
    (hh : |h| ≤ 1) (c : Fin N) (i j : T) :
    Bound μ (fun σ => D d w β p h c σ i j) (entryCost d w β K p a i j) := by
  have hs := scale_nonneg hb
  have h₁ := (bound_dDrift hd μ β p h c i j).add (bound_drift hd ha hb hh c i j)
  have h₂ := (bound_drift hd ha hb hh c j i).add (bound_dScore hd ha hb hh c i j)
  have h₃ := bound_mixed d w ha hb (score_reading hb hh p c i) (score_reading hb hh p c j) hs hs
  simp_rw [third_comm _ _ _ (score β p h c i _) (score β p h c j _)] at h₃
  have h₄ := (h₁.add (h₂.add h₃)).mul
    (continuous_mean (H := action β p h) (G := fun _ => bit j) Sign.continuous_action
      (fun _ => continuous_const)) zero_le_one
    (fun σ => mean_abs _ σ (X := bit j) fun ε => (bit_abs j ε).le)
  refine ((bound_factor hd ha hb hh c i j).add h₄).mono (le_of_eq ?_)
  rw [(ha.wide p).symm j i,edge_symm β p j i,hd.symm j i]
  unfold entryCost
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form
end
