module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Uniform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Moving-rate limit of an actual step. The primitive controls the
divergence in the full physical space. A lower bound on a magnetic
projection is unnecessary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak

open Selection.Speed Filter Set Real
open scoped Topology

/-- A single observation of a step, before any of the thresholds have
been chosen. The outer interval and rate can vary with the observation. -/
structure Sample where
  ν : ℝ
  L : ℝ
  R : ℝ
  j : ℕ

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {F O K : Set X} {m : X → ℝ}
  {b : ℝ → ℝ} {t₀ θ κ C ε : ℝ}

namespace Sample

def depth (x : Sample) : ℝ :=
  min x.L (min ((x.j : ℝ) - x.L) (x.R - (x.j + 1 : ℕ)))

def Valid (E : Correction Y F O m b t₀) (x : Sample) : Prop :=
  x.ν ∈ Ioc 0 E.ν ∧ x.ν ≤ 1 ∧ 0 ≤ x.L ∧ E.T ≤ x.L ∧
    ∀ s ∈ Icc x.L x.R, Y s ∈ O

def size (E : Correction Y F O m b t₀) (x : Sample) : ℝ :=
  amplitude b t₀ E.β x.ν x.L x.R x.j

def normalized (E : Correction Y F O m b t₀) (x : Sample) : ℝ :=
  (E.G x.L x.R (x.j + 1) - E.G x.L x.R x.j) / size E x ^ 2

variable {E : Correction Y F O m b t₀} {x : Sample}

theorem Valid.size_pos (hx : Valid E x) : 0 < size E x :=
  add_pos_of_nonneg_of_pos (exponential_nonneg hx.1.1.le E.nonneg E.bound _) (sigma_pos _ _ _ _ _)

theorem Valid.depth_le (hx : Valid E x) : x.depth ≤ x.j :=
  (min_le_right _ _).trans ((min_le_left _ _).trans (sub_le_self _ hx.2.2.1))

end Sample

/-- The limiting scalar norm and divergence norm satisfy the physical
gradient inequality. The last estimate is the starting-wall comparison
with a prescribed residual, measured in units of the amplitude. -/
def StepLimit (E : Correction Y F O m b t₀) (θ C : ℝ) : Prop :=
  ∀ x : ℕ → Sample, (∀ i, Sample.Valid E (x i)) →
    Tendsto (Sample.depth ∘ x) atTop atTop → Tendsto (Sample.ν ∘ x) atTop (𝓝 0) →
    ∀ P ∈ F, Tendsto (fun i => Y (x i).j) atTop (𝓝 P) →
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ U V : ℝ, 9 * V ^ 2 ≤ 18 * U ^ 2 ∧
      Tendsto (fun i => Sample.normalized E (x (k i))) atTop (𝓝 (π ^ 4 / 3 * U ^ 2)) ∧
      ∀ᶠ i in atTop, b (x (k i)).j / Sample.size E (x (k i)) ≤ θ / 2 + C * V

/-- If the primitive gradient equals minus three times the divergence,
the bound on the quadratic form of the gradient gives the norm estimate. -/
theorem gradient_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P V : Fin 3 → H) (U : H)
    (h : ∀ i, P i = (-3 : ℝ) • V i) (hp : ∑ i, ‖P i‖ ^ 2 ≤ 18 * ‖U‖ ^ 2) :
    9 * (√(∑ i, ‖V i‖ ^ 2)) ^ 2 ≤ 18 * ‖U‖ ^ 2 := by
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hp
  rw [h, norm_smul, mul_pow]
  norm_num

/-- Positive part of the limiting signed increment at a visible step. -/
def stepGain (θ C : ℝ) : ℝ := π ^ 4 / 6 * (θ / (2 * C)) ^ 2

theorem fraction_pos (hκ : 0 < κ) : 0 < fraction κ :=
  div_pos hκ (mul_pos (by norm_num) (exp_pos _))

theorem stepGain_pos (hθ : 0 < θ) (hC : 0 < C) : 0 < stepGain θ C := by
  unfold stepGain
  positivity

private theorem stepGain_le {U V : ℝ} (hθ : 0 < θ) (hC : 0 < C)
    (h : 9 * V ^ 2 ≤ 18 * U ^ 2) (hV : θ ≤ θ / 2 + C * V) :
    stepGain θ C ≤ π ^ 4 / 3 * U ^ 2 := by
  have hle : θ / (2 * C) ≤ V := by
    rw [div_le_iff₀ (mul_pos two_pos hC)]
    linarith only [hV]
  have hh := pow_le_pow_left₀ (div_pos hθ (mul_pos two_pos hC)).le hle 2
  unfold stepGain
  have hm : (θ / (2 * C)) ^ 2 ≤ 2 * U ^ 2 := by linarith only [h, hh]
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ π ^ 4 / 6)).trans_eq (by ring)

variable {E : Correction Y F O m b t₀}

private theorem Sample.Valid.signed {x : Sample} (hx : Sample.Valid E x)
    {U V : ℝ} (hκ : 0 < κ) (hC : 0 < C) (h : 9 * V ^ 2 ≤ 18 * U ^ 2)
    (hn : π ^ 4 / 3 * U ^ 2 - ε ≤ Sample.normalized E x)
    (hb : b x.j / Sample.size E x ≤ fraction κ / 2 + C * V) :
    Signed b (amplitude b t₀ E.β x.ν x.L x.R) (E.G x.L x.R) κ
      (stepGain (fraction κ) C) ε x.j := by
  have hp := hx.size_pos
  rw [Sample.normalized, le_div_iff₀ (pow_pos hp 2), sub_mul, sub_le_iff_le_add] at hn
  refine le_trans ?_ hn
  unfold activeCost
  split
  · rename_i ha
    have hl := ((le_div_iff₀ hp).mpr ha).trans hb
    exact mul_le_mul_of_nonneg_right (stepGain_le (fraction_pos hκ) hC h hl) (sq_nonneg _)
  · rw [mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sq_nonneg _)

/-- Choose the rate and real neighborhood uniformly from the limit on
sequences whose rate tends to zero. The tolerance is arbitrary here. -/
theorem StepLimit.uniform (h : StepLimit E (fraction κ) C) (hκ : 0 < κ) (hC : 0 < C)
    (d : Gauge F) (hc : Trajectory Y K) (hε : 0 < ε) :
    ∃ U : Set X, IsOpen U ∧ F ⊆ U ∧ ∃ T δ : ℝ, 0 < δ ∧
      ∀ x : Sample, Sample.Valid E x → T ≤ x.depth → x.ν ≤ δ → Y x.j ∈ U →
        Signed b (amplitude b t₀ E.β x.ν x.L x.R) (E.G x.L x.R) κ
          (stepGain (fraction κ) C) ε x.j := by
  apply d.uniform hc (fun x => (x.j : ℝ)) Sample.depth Sample.ν (Sample.Valid E)
    (fun x => Signed b (amplitude b t₀ E.β x.ν x.L x.R) (E.G x.L x.R) κ
      (stepGain (fraction κ) C) ε x.j) (fun _ hx => hx.depth_le) (fun _ hx => hx.1.1.le)
  intro x hx ht hν P hP hY
  obtain ⟨k, _, u, v, huv, hn, hb⟩ := h x hx ht hν P hP hY
  have hi := hn.eventually (le_mem_nhds (sub_lt_self _ hε))
  obtain ⟨i, h₁, h₂⟩ := (hi.and hb).exists
  exact ⟨k i, (hx _).signed hκ hC huv h₁ h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak
