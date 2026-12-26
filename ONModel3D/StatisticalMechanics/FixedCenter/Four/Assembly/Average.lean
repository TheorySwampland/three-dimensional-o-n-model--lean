module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Assembly.Node
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Final.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Finish.Result

/-! Choose a mesh only after fixing the volume. The node is selected after integrating in the rotation angle. -/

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

variable [Nonempty V]

theorem average (r : Regime.Small G.β t) (hd : Fill.Degree G)
    (hv : ∀ e, |v e| ≤ t) (hu : ∀ e, |2*u e| ≤ 1) (hw : Word.Ready G t W) :
    ∀ᶠ n : ℕ in atTop, 0 < n →
      Shift.Entropy (Ready.law G v t n) (G.law (2*n) (Ito.size (b t) n))
        (Ready.D G.β * Fintype.card V * t^2) →
      ∃ j ∈ Ito.later n, Orbit.drop G u (b t) (Ready.law G v t n) j ≤
        Pay.turn G.β (Ready.D G.β) W (Spot.constant N G.β) t
          (Fintype.card V) (Fintype.card (Side E))
          (Tilted.gain G u) (Tilted.gain G (fun e => 2*u e)) := by
  filter_upwards [Drop.bound hd r hv (Lifted.half_field u hu) W (Spot.constant N G.β)]
    with n h hn he
  exact h hn he fun θ _ hj =>
    Angle.bound r hv hn hd hu hw he θ hj (Spot.one_le_constant N G.β)
      (node r hv hn hd hu he θ hj)

/-- The only use of the periodic geometry here is the availability of
single-edge insertion bounds at all sufficiently short observation times. -/
def Controls (G : Graph N V E) (v : E → ℝ) : Prop :=
  ∀ (m : ℕ) (Δ : ℝ), 0 < Δ → Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β) →
    (m:ℝ)*Δ ≤ Buffer.threshold G.β → ∀ e, Radial.Control G v m Δ e

omit [Nonempty V] [DecidableEq V] [DecidableEq E] in
theorem Controls.mesh (hr : Controls G v) (r : Regime.Small G.β t) (hn : 0 < n) :
    ∀ e, Radial.Control G v (2*n) (Ito.size (b t) n) e := by
  apply hr _ _ (Ito.size_pos r.time hn)
  · rw [length _ hn]; exact r.short
  · rw [length _ hn]; exact r.buffer

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Assembly
end
