module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pass from the unnormalized exchange identity on one actual step
to its finite-part limit. Both the lattice error in the identity and
the additive errors in the curvature bounds are kept until division. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature

open Filter Real Set MeasureTheory Function
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {F O : Set X} {m : X → ℝ}
  {b : ℝ → ℝ} {t₀ : ℝ}

/-- The unnormalized mixed response does not depend on the rate.
The error before integrating in curvature has a larger exponent δ.
The smaller exponent ε after integration may depend on the two cutoffs.
Both are fixed before the choice of window rate. -/
structure Identity (E : Correction Y F O m b t₀) (w : Cutoff) (γ : ℝ) where
  δ : ℝ
  ε : ℝ
  C : ℝ
  N : ℝ
  diff : ℝ → ℝ → ℕ → ℝ → ℝ → ℝ
  rate : 0 < γ
  room : 4 * γ ≤ δ
  decay : 0 < ε
  comparison : 0 ≤ C
  measurable : ∀ x : Sample, Sample.Valid E x → N ≤ x.depth →
    Measurable (uncurry (diff x.L x.R x.j))
  estimate : ∀ x : Sample, Sample.Valid E x → N ≤ x.depth → ∀ t ∈ Ioc (0 : ℝ) 1,
    Raw C (γ * atStep E x) (Sample.size E x ^ 2) (exp (-(δ * atStep E x)))
      (diff x.L x.R x.j t)
  exchange : ∀ x : Sample, Sample.Valid E x → N ≤ x.depth →
    |E.G x.L x.R (x.j + 1) - E.G x.L x.R x.j -
      w.average (γ * atStep E x) (diff x.L x.R x.j)| ≤ C * exp (-(ε * atStep E x))

variable {E : Correction Y F O m b t₀} {w : Cutoff} {γ : ℝ} {x : ℕ → Sample}

namespace Identity

def quotient (H : Identity E w γ) (z : Sample) (t s : ℝ) : ℝ :=
  H.diff z.L z.R z.j t s / Sample.size E z ^ 2

theorem positive (H : Identity E w γ) : 0 < H.δ :=
  (mul_pos (by norm_num) H.rate).trans_le H.room

theorem controlled (H : Identity E w γ) (h : ∀ i, Sample.Valid E (x i))
    (ht : Tendsto (Sample.depth ∘ x) atTop atTop) (hν : Tendsto (Sample.ν ∘ x) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∀ t ∈ Ioc (0 : ℝ) 1,
      Controlled (2 * H.C) (γ * atStep E (x i)) (H.quotient (x i) t) := by
  have hm := tendsto_atStep h ht
  have hx := Real.tendsto_exp_atTop.comp (hm.const_mul_atTop H.rate)
  filter_upwards [ht.eventually_ge_atTop H.N, hm.eventually_ge_atTop 0,
    hx.eventually_ge_atTop 2, eventual_error H.positive h ht hν] with i hi h₀ h₂ he
  intro t htime
  refine (H.estimate (x i) (h i) hi t htime).controlled h₂ (pow_pos (h i).size_pos _) (he.trans ?_)
  rw [exp_le_exp, neg_le_neg_iff]
  linarith only [mul_le_mul_of_nonneg_right H.room h₀]

private theorem residual (H : Identity E w γ) (h : ∀ i, Sample.Valid E (x i))
    (ht : Tendsto (Sample.depth ∘ x) atTop atTop) (hν : Tendsto (Sample.ν ∘ x) atTop (𝓝 0)) :
    Tendsto (fun i => Sample.normalized E (x i) -
      w.average (γ * atStep E (x i)) (H.quotient (x i))) atTop (𝓝 0) := by
  have he := (tendsto_error H.decay h ht hν).const_mul H.C
  rw [mul_zero] at he
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [ht.eventually_ge_atTop H.N] with i hi
  dsimp only [Function.comp_apply, Sample.normalized]
  unfold quotient
  rw [w.average_div, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg (Sample.size E (x i))), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (H.exchange _ (h i) hi) (sq_nonneg _)

/-- The finite part in the limiting field is precisely the normalized
actual increment, with the same time labels and chosen chart values. -/
theorem normalized (H : Identity E w γ) (h : ∀ i, Sample.Valid E (x i))
    (ht : Tendsto (Sample.depth ∘ x) atTop atTop) (hν : Tendsto (Sample.ν ∘ x) atTop (𝓝 0))
    {g : ℝ → ℝ} {v : ℝ}
    (hf : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ s > 0,
      Tendsto (fun i => H.quotient (x i) t s) atTop (𝓝 (g s))) (hv : HasPart g v) :
    Tendsto (fun i => Sample.normalized E (x i)) atTop (𝓝 v) := by
  have hm : ∀ᶠ i in atTop, AEStronglyMeasurable
      (fun t => w.reading (γ * atStep E (x i)) (H.quotient (x i) t))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    filter_upwards [ht.eventually_ge_atTop H.N] with i hi
    exact (w.measurable_reading _ (F := H.quotient (x i))
      ((H.measurable _ (h i) hi).div_const _)).aestronglyMeasurable
  have ha := w.tendsto_average ((tendsto_atStep h ht).const_mul_atTop H.rate)
    (H.controlled h ht hν) hm hf hv
  have ha' := (H.residual h ht hν).add ha
  rw [zero_add] at ha'
  exact ha'.congr fun _ => sub_add_cancel _ _

end Identity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature
