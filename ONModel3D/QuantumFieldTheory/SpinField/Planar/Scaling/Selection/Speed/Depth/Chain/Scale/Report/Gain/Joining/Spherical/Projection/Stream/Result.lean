module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.Fee
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Bound the re-emitted columns on the common high complement
and on the retained source. The output space may be the ordinary
slot or the actual spherical graph space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow Network.Flow.Slot Calibration.High
open BoundedContinuousFunction
open scoped Ring

namespace Stream

open Critical
open Network.Eliminate (low)
open Network.Flow.Joint.Change (exterior exterior_analytic)

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)

local notation "W" => Table.Map X.F.Tone
local notation "E" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "τ" => (X.m.a*X.F.ratio.val^3)

set_option maxHeartbeats 800000
set_option maxRecDepth 3000

open Acceleration Acceleration.Shift

local notation "L" => low Q Δ p
local notation "B" => X.F.ratio.val
variable {j n : ℕ} {v : Table.Map X.F.Tone}

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

variable (P : ℕ → (κ → ℝ) →L[ℝ] G) {D C : ℝ} (hf : Fees X v C)
    (hw : Window X v (n+1)) (hs : ∑ j ∈ range n, ‖P j‖ ≤ D)

include hf hw hs in
theorem emit_high (x : E) (b : Line V) (hb : ∀ i ≤ (0:ℤ), b i = 0)
    (hq : X.m.Q x + coordinate X.m b = 0) :
    ‖emit X P v n (x,b)‖ ≤
      (D*C*(1+C*gain X)) * (τ⁻¹)^(n+1) * (‖x‖+‖b‖) := by
  have h (j : ℕ) (hj : j ≤ n) := fee X hf x b
    (hw.high j (hj.trans (Nat.le_succ _)) x b hb hq)
    (le_add_of_nonneg_left (norm_nonneg x))
  exact (emit_bound X P hs x b h).trans_eq (by ring)

include hf hw hs in
theorem emit_low (x : L) :
    ‖emit X P v n (X.m.S x,0)‖ ≤
      (D*C^2*limit X) * ‖motion X.m (n+1) x‖ := by
  have ht := mul_pos X.m.positive X.h.radius
  have h (j : ℕ) (hj : j ≤ n) :
      τ^j * ‖X.arc j v (X.m.S x) + arc X j v 0‖ ≤
        limit X * (τ^(n+1)*‖motion X.m (n+1) x‖) := by
    rw [map_zero,add_zero]
    exact hw.low j (hj.trans (Nat.le_succ _)) x
  refine (emit_bound X P hs (X.m.S x) 0 (fun j hj =>
    fee X hf _ _ (h j hj) (norm_zero.le))).trans_eq ?_
  have he : (τ⁻¹)^(n+1)*τ^(n+1) = 1 := by
    rw [← mul_pow,inv_mul_cancel₀ ht.ne',one_pow]
  linear_combination D*C^2*limit X*‖motion X.m (n+1) x‖*he

end Stream


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
