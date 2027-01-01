module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.Transfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The high and low prices are uniform over cells, scales and arc
samples obeying the indicated common bounds on the direct arm,
template column and exterior stream. -/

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

open QFTInfra.Foundation (Point)

variable (P : ℕ → (κ → ℝ) →L[ℝ] G) (R : G →L[ℝ] G)
    (a b : G →L[ℝ] Line (κ → ℝ)) (z : Point 2)
    {C D J H : ℝ}

def charge (C D H : ℝ) :=
  max H (max (gain X) (D*C*(1+C*gain X)))

def highCost (C D H J : ℝ) := Carrier.gain (charge X C D H) J (overhead X J)

def lowCost (C D : ℝ) := max (limit X) (D*C^2*limit X)

theorem high_bound (hf : Fees X v C) (hw : Window X v (n+1))
    (hP : ∑ j ∈ range n, ‖P j‖ ≤ D)
    (hR : ‖R‖ ≤ H*(τ⁻¹)^(n+1)) (ha : ‖a‖ ≤ J) (hb : ‖b‖ ≤ J)
    (hz : ∀ x, ∀ j ≤ (0:ℤ), a x j = 0)
    (x : Carrier.State E G) (hx : X.m.Q x.1.1 = 0) :
    ‖transfer X P R a b z v n x‖ ≤ highCost X C D H J * (B^(n+1))^(-d) * ‖x‖ := by
  have hB : 0 < B := X.F.ratio.property
  have ht := mul_pos X.m.positive X.h.radius
  have he : (τ⁻¹)^(n+1) = (B^(n+1))^(-d) := by
    rw [X.radius,inv_pow,← Real.rpow_mul_natCast hB.le,mul_comm d,
      Real.rpow_mul hB.le,Real.rpow_natCast,Real.rpow_neg (by positivity : 0 ≤ B^(n+1))]
  rw [← he]
  have hJ := (norm_nonneg _).trans ha
  have hc : gain X ≤ charge X C D H := (le_max_left ..).trans (le_max_right ..)
  have hd : D*C*(1+C*gain X) ≤ charge X C D H := (le_max_right ..).trans (le_max_right ..)
  refine Carrier.move_bound X.m.Q X.m.S (coordinate X.m) a b (localMap X z v n)
    (emit X P v n) R X.m.project_S ((gain_pos X).le.trans hc) hJ
    (show 0 ≤ overhead X J by unfold overhead; positivity) (by positivity)
    ha (change_bound X a ha).1 (change_bound X b hb).2 ?_ ?_
    (hR.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))) x hx
  · intro y g hg
    exact (local_bound X z hw y _ (hz g) hg).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))
  intro y g hg
  exact (emit_high X P hf hw hP y _ (hz g) hg).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (by positivity)) (by positivity))

theorem low_bound (hf : Fees X v C) (hw : Window X v (n+1))
    (hP : ∑ j ∈ range n, ‖P j‖ ≤ D) (x : L) :
    ‖transfer X P R a b z v n (Carrier.pure (X.m.S x))‖ ≤
      lowCost X C D * ‖motion X.m (n+1) x‖ := by
  refine Carrier.move_low X.m.S (coordinate X.m) a b (localMap X z v n)
    (emit X P v n) R (motion X.m (n+1)) ?_ ?_ _
  · exact fun y => (local_low X z hw y).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  exact fun y => (emit_low X P hf hw hP y).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))

end Stream


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
