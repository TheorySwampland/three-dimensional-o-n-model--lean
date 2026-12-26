module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Angle.Scene
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Count.Result

/-! The singleton count budget is integrable on each rotated scene, before applying the annular comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Angle

open MeasureTheory Four.Stream
open Regime (C b R L)
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {u v : E → ℝ} {t W P : ℝ} {n : ℕ} {j : Fin (2*n)}

theorem strength (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n)
    (θ : ℝ) (hj : j ∈ Ito.later n) :
    ∀ᵐ x ∂Orbit.scene G θ (Ready.law G v t n) j, ∀ i,
      G.amp x.1 true i * G.T x.1 (Ito.time (b t) n j.val) x.2 true i ≤ 4 * C G.β t := by
  obtain ⟨hq, hT⟩ := support r hv hn θ hj
  have hc := r.center
  filter_upwards [hq, hT] with x hx hy i
  exact (mul_le_mul (hx.amp G true i) (hy i).2 (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

theorem integrable_tail (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n)
    (hu : ∀ e, |2 * u e| ≤ 1)
    (he : Shift.Entropy (Ready.law G v t n) (G.law (2*n) (Ito.size (b t) n))
      (Ready.D G.β * Fintype.card V * t^2))
    (θ : ℝ) (hj : j ∈ Ito.later n) :
    Integrable (fun x => ∑ i,
      Count.tail G u (Ito.time (b t) n j.val) (1/(2*b t)/48) x i)
      (Orbit.scene G θ (Ready.law G v t n) j) := by
  have := probability r hv hn θ j
  have hs := r.window.pos (Ito.time_mem r.time hn hj).1
  exact (Count.estimate G hu hs (short r hn hj) (entropy r hn he θ j) r.lambda
    (strength r hv hn θ hj) r.count).1

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Angle
end
