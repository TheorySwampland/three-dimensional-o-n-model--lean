module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Angle.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Drop.Result

/-! Apply the lifted comparison to both tails at every observation and all rotation angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Assembly

open MeasureTheory Filter PhaseDiagram Four.Stream
open Regime (C b R)
open Five.Closure (scale slack p)
open Five.Exchange (Cost)
open Leaf (Side)
open scoped Topology

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {u v : E → ℝ} {t W β : ℝ} {n l : ℕ}

theorem length (b : ℝ) (hn : 0 < n) : ((2*n : ℕ) : ℝ)*Ito.size b n = b := by
  push_cast
  exact Ito.mul_size b hn

theorem node (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n)
    (hd : Fill.Degree G) (hu : ∀ e, |2*u e| ≤ 1)
    (he : Shift.Entropy (Ready.law G v t n) (G.law (2*n) (Ito.size (b t) n))
      (Ready.D G.β * Fintype.card V * t^2))
    (θ : ℝ) {j : Fin (2*n)} (hj : j ∈ Ito.later n) :
    Spot.Compares G u (Ito.time (b t) n j.val) (1/(2*b t)) (C G.β t)
      (Spot.constant N G.β) (Orbit.scene G θ (Ready.law G v t n) j) :=
  Spot.compare hd (Ready.valid r hv hn) r.window (length _ hn).le r.power
    (Ito.time_mem r.time hn hj).1 θ j u _ (Angle.integrable_tail r hv hn hu he θ hj)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Assembly
end
