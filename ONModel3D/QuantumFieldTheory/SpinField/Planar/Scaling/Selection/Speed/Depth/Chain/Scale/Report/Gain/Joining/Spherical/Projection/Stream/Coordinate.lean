module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.Causal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Panel

/-! Read a supplementary source on the same denominator and the
same retained state as the ordinary panel. If the two coordinates
cancel, the total response has no nonpositive coefficients. -/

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

def coordinate : Line V →L[ℝ] U :=
  -m.π.comp ((evalCLM ℝ (0:ℤ)).comp ((R).comp (Z⁻¹ʳ)))

def signal (x : E) (b : Line V) := Z⁻¹ʳ b + relay h m.a m.v m.r x

theorem equation (x : E) (b : Line V) :
    Z (signal m x b) = b + Line.move 0 m.r (T (Line.atom x)) := by
  have he : Z (Z⁻¹ʳ b) = b :=
    congrArg (fun t : Transfer κ => t b) (Ring.mul_inverse_cancel _ m.invertible)
  rw [signal,map_add,he,relay_equation h m.v m.r m.a m.invertible]

omit [CompleteSpace H] in
theorem trace (x : E) (b : Line V) (hq : m.Q x + coordinate m b = 0) :
    (m.i.comp m.π) (R (signal m x b) 0) = 0 := by
  change -m.π (R (relay h m.a m.v m.r x) 0) + -m.π (R (Z⁻¹ʳ b) 0) = 0 at hq
  rw [add_comm,← neg_add,neg_eq_zero] at hq
  rw [signal,map_add,_root_.add_apply,ContinuousLinearMap.comp_apply,map_add,hq,map_zero]

theorem past_vanish (x : E) (b : Line V) (hb : ∀ j ≤ (0:ℤ), b j = 0)
    (hq : m.Q x + coordinate m b = 0) :
    ∀ j ≤ (0:ℤ), signal m x b j = 0 := by
  have hz : ‖past (base m.t m.f m.g m.D (m.a*γ) (signal m x b))‖ ≤ 0 := by
    rw [← m.denominator_base,equation]
    apply past_le _ le_rfl
    intro j hj
    rw [_root_.add_apply,hb j hj,Line.move_apply,sub_zero,
      (positive_causal h m.a).before x hj,map_zero,zero_add,norm_zero]
  exact past_zero _ ((control_past m.control (mul_pos m.positive h.radius).le m.radius
    m.split _ (trace m x b hq)).trans (mul_nonpos_of_nonneg_of_nonpos
      (priceBound_nonneg m.split) hz))

theorem identity (n : ℕ) (x : E) (b : Line V) (hb : ∀ j ≤ (0:ℤ), b j = 0)
    (hq : m.Q x + coordinate m b = 0) :
    renewal (fun j => m.a • h.advance j) (p.column η) m.D m.r n x +
      feed (fun j => m.a • h.advance j) (p.column η) m.D m.r n b =
      whole T (p.column η) x (signal m x b) n := by
  have hd (z : V) : m.D (m.g.comp m.f z) = z :=
    congrArg (fun L : Block κ => L z) m.control.dual
  have hz := m.denominator_base
  rw [base,column_series h p m.r _ m.read] at hz
  exact causal (p.column η) m.D m.r (positive_causal h m.a) hd hz n x b _
    (equation m x b) (past_vanish m x b hb hq)

end Stream


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
