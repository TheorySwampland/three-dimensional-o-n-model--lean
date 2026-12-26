module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit.Support
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready.Mark

/-! The entropy and compact support hypotheses hold at each observation after any common rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Angle

open MeasureTheory Four.Stream
open Regime (C b R L)
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {u v : E → ℝ} {t W P : ℝ} {n : ℕ} {j : Fin (2*n)}

theorem probability (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n)
    (θ : ℝ) (j : Fin (2*n)) :
    IsProbabilityMeasure (Orbit.scene G θ (Ready.law G v t n) j) := by
  have := Ready.probability r hv hn
  exact Orbit.scene_probability G θ (Ready.law G v t n) j

theorem support (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n)
    (θ : ℝ) (hj : j ∈ Ito.later n) :
    (∀ᵐ x ∂Orbit.scene G θ (Ready.law G v t n) j, Flow.Bounded (2 * C G.β t) x.1) ∧
      ∀ᵐ x ∂Orbit.scene G θ (Ready.law G v t n) j,
        ∀ i, G.T x.1 (Ito.time (b t) n j.val) x.2 true i ∈ Set.Icc (1/2:ℝ) 2 := by
  have hg : ∀ᵐ ω ∂Ready.law G v t n, Label.Good (C G.β t) (R G.β t) ω :=
    (Ready.valid r hv hn).good _
  obtain ⟨hq,hx⟩ := Orbit.scene_support G r.window hg θ j
  refine ⟨hq, ?_⟩
  filter_upwards [hq, hx] with x hq' hx'
  exact r.window.box G (Ito.time_mem r.time hn hj).1 hq' hx'

theorem entropy (r : Regime.Small G.β t) (hn : 0 < n)
    (he : Shift.Entropy (Ready.law G v t n) (G.law (2*n) (Ito.size (b t) n))
      (Ready.D G.β * Fintype.card V * t^2))
    (θ : ℝ) (j : Fin (2*n)) :
    Shift.Entropy (Orbit.scene G θ (Ready.law G v t n) j)
      (G.snap (Ito.time (b t) n j.val)) (Ready.D G.β * t^2 * Fintype.card V) := by
  rw [mul_right_comm (Ready.D G.β)]
  exact Balance.entropy_snapshot G r.time hn j.isLt.le
    (Balance.entropy_map he (Rotation.world_preserving G θ _ _))

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem short (r : Regime.Small G.β t) (hn : 0 < n) (hj : j ∈ Ito.later n) :
    Endpoint.cost 1 * Ito.time (b t) n j.val ≤ 1 / (16 * G.β) :=
  (mul_le_mul_of_nonneg_left (Ito.time_mem r.time hn hj).1.2
    (Endpoint.cost_nonneg zero_le_one)).trans r.short

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Angle
end
