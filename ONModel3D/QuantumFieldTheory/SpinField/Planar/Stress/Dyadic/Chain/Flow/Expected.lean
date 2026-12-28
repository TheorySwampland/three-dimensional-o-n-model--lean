module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Flow.Envelope

/-! # Two derivatives of a posterior expectation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Flow

open Posterior

variable {Ω : Type} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}


variable {I : Type} [Fintype I] {S : I → Curve ν} {y : I → ℝ} {H : Ω → ℝ}
    {K t : ℝ}

namespace Budget

theorem first (h : Budget S y H K t) {X : Path ν} {d : ℕ} (hx : PathBound X H d t)
    (hd : d ≤ 5) : First (average S y X) (K ^ 3) t := by
  have hp : 1 ≤ K := by linarith only [h.cost]
  have h₁ : |average S y X t| ≤ K := h.mean _ (hx.value.mono h.large (by omega))
  have h₂ : |average S y (scorePath S y) t| ≤ K :=
    h.mean _ (h.score.value.mono h.large (by decide))
  refine ⟨fun u => (average_derivative S y X u).differentiableAt,
    h₁.trans (le_self_pow₀ hp (by decide)), ?_⟩
  rw [(average_derivative S y X t).deriv]
  have hr := h.mean _ (hx.rate.mono h.large (show d ≤ 6 by omega))
  have hs : |average S y (X.mul (scorePath S y)) t| ≤ K :=
    h.mean _ ((hx.value.mul h.score.value).mono h.large (by omega))

  refine (abs_add_le _ _).trans ((add_le_add hr ((abs_sub _ _).trans
    (add_le_add (d := K * K) hs ?_))).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) (zero_le_one.trans hp)
  · linarith only [mul_le_mul_of_nonneg_right h.cost (sq_nonneg K),
      le_self_pow₀ hp (show (2 : ℕ) ≠ 0 by decide), sq_nonneg K]

theorem second (h : Budget S y H K t) {X : Curve ν} (hx : CurveBound X H 3 t) :
    Second (average S y X.toPath) (K ^ 7) t := by
  have hp : 1 ≤ K := by linarith only [h.cost]
  have h₁ := h.first hx.path (by decide)
  have h₂ := h.first h.score (by decide)
  have h₃ := h.first (hx.path.mul h.score h.large) (by decide)
  have h₄ := h.first hx.speed (by decide)
  refine ⟨h₁.mono (pow_le_pow_right₀ hp (by decide)), ?_⟩
  have he : deriv (average S y X.toPath) =
      average S y X.speed +
        (average S y (X.toPath.mul (scorePath S y)) -
          average S y X.toPath * average S y (scorePath S y)) :=
    funext fun u => (average_derivative S y X.toPath u).deriv
  rw [he]
  refine (h₄.add (h₃.sub (h₁.mul h₂))).mono ?_
  linarith only [mul_le_mul_of_nonneg_right h.cost (show 0 ≤ K ^ 6 by positivity),
    pow_le_pow_right₀ hp (show 3 ≤ 6 by decide), show 0 ≤ K ^ 6 by positivity]

end Budget

/-- A common score differentiated along a single moving position.
The third observable gives the change of the common score on that row. -/
def reaction (S : I → Curve ν) (y : I → ℝ) (X Y Z : Curve ν) : ℝ → ℝ :=
  average S y Z.toPath + (average S y (X.mul Y).toPath -
    average S y X.toPath * average S y Y.toPath)

theorem Budget.reaction (h : Budget S y H K t) {X Y Z : Curve ν}
    (hx : CurveBound X H 1 t) (hy : CurveBound Y H 1 t) (hz : CurveBound Z H 1 t) :
    Second (Flow.reaction S y X Y Z) (K ^ 15) t := by
  have hp : 1 ≤ K := by linarith only [h.cost]
  have h₁ := h.second (hx.mono h.large (show 1 ≤ 3 by decide))
  have h₂ := h.second (hy.mono h.large (show 1 ≤ 3 by decide))
  have h₃ := h.second (hx.mul hy h.large)
  have h₄ := h.second (hz.mono h.large (show 1 ≤ 3 by decide))
  refine (h₄.add (h₃.sub (h₁.mul h₂))).mono ?_
  linarith only [mul_le_mul_of_nonneg_right h.cost (show 0 ≤ K ^ 14 by positivity),
    pow_le_pow_right₀ hp (show 7 ≤ 14 by decide), show 0 ≤ K ^ 14 by positivity]

variable {L : ℝ}

def allowance (L : ℝ) := Real.exp (2 * L ^ 4)

theorem allowance_large (hl : 64 ≤ L) : 8 ≤ allowance L := by
  apply le_trans _ (Real.add_one_le_exp _)
  linarith only [hl, le_self_pow₀ (show 1 ≤ L by linarith) (by decide : (4 : ℕ) ≠ 0)]

theorem allowance_pow (hl : 64 ≤ L) {d : ℕ} (hd : d ≤ 15) :
    allowance L ^ d ≤ Real.exp (L ^ 5) := by
  rw [allowance, ← Real.exp_natCast_mul, Real.exp_le_exp]
  have hp : (d : ℝ) ≤ 15 := by exact_mod_cast hd
  linarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ L ^ 4 by positivity),
    mul_le_mul_of_nonneg_right hl (show 0 ≤ L ^ 4 by positivity), show 0 ≤ L ^ 4 by positivity]

def Regular (S : I → Curve ν) (y : I → ℝ) (L : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ H, Budget S y H (allowance L) t

theorem Regular.log_step {T : I × Fin 2 → Curve ν} {z : I × Fin 2 → ℝ}
    (h : Regular T z L) (hl : 64 ≤ L) :
    Report.Step (fun t => Real.log (marginal ν (table T t) z))
      (average T z (scorePath T z) 0) (Real.exp (L ^ 5)) := by
  have he : deriv (fun t => Real.log (marginal ν (table T t) z)) =
      average T z (scorePath T z) := funext fun u => (log_derivative T z u).deriv
  have hf (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      First (average T z (scorePath T z)) (Real.exp (L ^ 5)) u := by
    obtain ⟨_, ha⟩ := h u hu
    exact (ha.first ha.score (by decide)).mono (allowance_pow hl (by decide))
  refine ⟨fun u _ => (log_derivative T z u).differentiableAt,
    (log_derivative T z 0).deriv, fun u hu => ?_, fun u hu => ?_⟩
  · rw [he]
    exact (hf u hu).diff u
  rw [he]
  exact (hf u hu).rate

theorem average_step {X : Curve ν} (hl : 64 ≤ L)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ H, Budget S y H (allowance L) t ∧ CurveBound X H 1 t) :
    Report.Step (average S y X.toPath)
      (posterior ν (table S 0) y (X.vel 0) +
        (average S y (X.toPath.mul (scorePath S y)) 0 -
          average S y X.toPath 0 * average S y (scorePath S y) 0)) (Real.exp (L ^ 5)) := by
  apply Second.step _ (average_derivative S y X.toPath 0)
  intro u hu
  obtain ⟨_, ha, hb⟩ := h u hu
  exact (ha.second (hb.mono ha.large (by decide))).mono (allowance_pow hl (by decide))

theorem reaction_step {X Y Z : Curve ν} {d : ℝ} (hl : 64 ≤ L)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ H, Budget S y H (allowance L) t ∧
      CurveBound X H 1 t ∧ CurveBound Y H 1 t ∧ CurveBound Z H 1 t)
    (hd : HasDerivAt (reaction S y X Y Z) d 0) :
    Report.Step (reaction S y X Y Z) d (Real.exp (L ^ 5)) := by
  apply Second.step _ hd
  intro u hu
  obtain ⟨_, ha, hx, hy, hz⟩ := h u hu
  exact (ha.reaction hx hy hz).mono (allowance_pow hl (by decide))

end Flow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
