module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.Coordinate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform high-band estimate for the ordinary output of an
arbitrary bounded causal input stream. The low state is the sum
of the ordinary and supplementary coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow Network.Flow.Slot Calibration.High
open BoundedContinuousFunction
open scoped Ring

namespace Stream

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (m : Panel h p H U)

local notation "E" => Mass F u
local notation "V" => (κ → ℝ)
local notation "Z" => denominator F γ m.v
local notation "T" => (m.a • h.positive)
local notation "R" => state ((m.a*γ) • m.t) m.f m.g m.D

set_option maxHeartbeats 600000

def excess : Line V →L[ℝ] Line E :=
  (T).comp ((Line.move 0 (p.column η)).comp (Z⁻¹ʳ))

def correction (n : ℕ) : Line V →L[ℝ] E :=
  ((m.a*γ)⁻¹)^n • feed (fun j => m.a • h.advance j) (p.column η) m.D m.r n

omit [CompleteSpace H] in
theorem response (x : E) (b : Line V) :
    whole T (p.column η) x (signal m x b) =
      kernel h p m.a m.v m.r (Line.atom x) + excess m b := by
  rw [apply_kernel,whole,signal,map_add,map_add T]
  change _ = _ + T (Line.move 0 (p.column η) ((Z⁻¹ʳ) b))
  abel

theorem estimate (n : ℕ) (x : E) (b : Line V) (hb : ∀ j ≤ (0:ℤ), b j = 0)
    (hq : m.Q x + coordinate m b = 0) :
    ‖m.lift n x + correction m n b‖ ≤
      ((m.a*γ)⁻¹)^n * (m.gain*‖x‖ + ‖excess m‖*‖b‖) := by
  have hp := mul_pos m.positive h.radius
  rw [Panel.lift,raw,correction,_root_.smul_apply,_root_.smul_apply,← smul_add,
    identity m n x b hb hq,response,norm_smul_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left
    (((_ : Line E).norm_coe_le_norm _).trans ((norm_add_le _ _).trans ?_)) (by positivity)
  refine add_le_add ?_ ((excess m).le_opNorm b)
  exact (kernel h p m.a m.v m.r).le_opNorm_of_le
    (Line.atom.le_of_opNorm_le Line.atom_norm x |>.trans_eq (one_mul _))

end Stream


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
