module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Price
import Mathlib.Tactic.Positivity

/-! Recover the low coordinate from the measured graph test uniformly in the cell and its mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Measurement

open Filter
open scoped Topology Classical Ring
open Network Network.Flow
open Network.Eliminate (low Label averaged)
open Network.Flow.Slot (Mass dimension)
open Calibration.High (Supply)
open Mark (negative)
open Mark.Orbit (push)
open Critical (Spacing)
open Critical.Interaction (UnitTwoPoint)
open Atlas (Cell)
open Registration
open Registration.Arm (Anchor)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Equator.Rigid (normalizedKernel)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η θ : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {sp : Spectrum Q Δ}
    {F : Frame κ} {M : Model F} {K : ℝ} {s : Spacing}
    {n m b : ℕ} {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {C A : ℝ} {t : Grade.Raw l book θ C A Δ} {v : Table.Map X.F.Tone}

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "G" => N Graph
local notation "W" => Carrier.Common E
local notation "S" => sectionMap X sp
local notation "τ₀" => (X.m.a*X.F.ratio.val^3)
local notation "H" => Patch.sizeFee F book θ C M

variable (w : Measurement X sp M K s t v m b)

variable (m₀ : Patch.Mesh M K n)
    (a : Patch.Outlet M K (X.m.a*X.F.ratio.val^3) (Patch.sizeFee F book θ C M) s n)
    (i : Cell (n*b)) (y : Carrier.Common (Mass X.F u))

local notation "L" => w.link m₀
local notation "P" => lookup X (w.outlet m₀)
local notation "P′" => lookup X a

local notation "D" => Coupling.panel X S M K τ₀ H s

theorem recover_one {ε : ℝ} (hc : ‖X.m.Q - Recovery.retained X m v‖ ≤ ε / D)
    (hy : y ∈ w.incoming m₀ {i}) :
    ‖X.m.Q y.1.1 - P {i} (Carrier.total y)‖ ≤ ε*‖y‖ := by
  have hp : 0 < D := zero_lt_one.trans_le (panel_one X S w.price.pos (abs_nonneg _))
  have hh : ‖(toFace S P i y).1.1‖ ≤ D * ‖y‖ := by
    refine (Carrier.first _).trans ?_
    rw [toFace,ContinuousLinearMap.comp_apply,orient_norm]
    exact (Carrier.leave S (P {i})).le_of_opNorm_le
      ((Carrier.leave_bound S (P {i})).trans
        (panel_bound X S (w.outlet m₀) w.price.pos (abs_nonneg _) {i})) y
  rw [w.difference m₀ i y hy]
  refine ((X.m.Q - Recovery.retained X m v).le_of_opNorm_le hc _).trans ?_
  refine (mul_le_mul_of_nonneg_left hh (le_trans (by positivity) hc)).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne']

theorem recovery (X : Supply κ Q Δ p d u η) (sp : Spectrum Q Δ)
    (M : Model F) (K : ℝ) (s : Spacing) (book : Mark.Book κ) (θ : Wide) (C : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ v in 𝓝 X.base, ∀ {b n : ℕ} {o : F.Tables}
      {l : Grade.Gain F o} {A : ℝ} {t : Grade.Raw l book θ C A Δ}
      (w : Measurement X sp M K s t v m b)
      (m₀ : Patch.Mesh M K n) (i : Cell (n*b)) (y : Carrier.Common (Mass X.F u)),
        y ∈ w.incoming m₀ {i} →
          ‖X.m.Q y.1.1 - lookup X (w.outlet m₀) {i} (Carrier.total y)‖ ≤ ε*‖y‖ := by
  let R := Coupling.panel X (sectionMap X sp) M K (X.m.a*X.F.ratio.val^3)
    (Patch.sizeFee F book θ C M) s
  have hp : 0 < R := zero_lt_one.trans_le
    (panel_one X (sectionMap X sp) (mul_pos X.m.positive (pow_pos X.F.ratio.property _))
      (abs_nonneg _))
  filter_upwards [Recovery.close X (div_pos hε hp)] with m hm
  filter_upwards [hm] with v hv b n o l A t w m₀ i y hy
  exact w.recover_one m₀ i y hv hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Measurement
end
