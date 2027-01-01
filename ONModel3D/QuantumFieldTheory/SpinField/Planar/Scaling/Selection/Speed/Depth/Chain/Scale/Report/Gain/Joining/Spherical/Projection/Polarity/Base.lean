module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Socket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Equivariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read the low coordinate of a reversed causal stream in the physical band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity

open Network Network.Flow Critical
open Eliminate (Label low averaged)
open Mark (negative)
open Mark.Orbit (polarity push)
open Slot (Local Mass Line)
open Equator.Rigid (normalizedKernel)
open Calibration.High (Supply)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p₀ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)
    (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p₀))
    {b : Mark.Book κ} {J : Mark.Space ℝ →ₗ[ℝ] ℝ}
    {c : κ → Label b.lo b.hi →₀ ℝ} {r : κ → Mobius.Table.Outside →₀ ℝ}
    (he : X.F.ends = b.ends) (hc : b.left = averaged s.system s.orthogonal e c)
    (hr : b.right = averaged s.system s.orthogonal e r)
    (h : Mark.Agrees J (normalizedKernel Q) Δ) (hs : Mark.Similar J)
    (hi : Mark.Orbit.Invariant b ℝ) (hg : Mark.Keeps J negative)

local notation "E" => Mass X.F u

include he hr h hs hi hg

theorem receive (x : E) : U s e (X.m.r x) = X.m.r (push negative x) := by
  funext j
  let f (n : Fin X.F.ends.count) :=
    Slot.pairing X.h.fit.one X.h.upper η (X.F.topWord n Frame.unit.2) X.o X.base
  have hr₀ (y : E) (i : κ) : X.m.r y i = ∑ n, X.F.ends.left i n * f n y := by
    rw [X.row,Joint.Change.exterior_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [U_apply,hr₀]
  rw [← rows s e he hr (fun n => f n x)]
  exact Finset.sum_congr rfl fun n _ => congrArg (_ * ·) (socket X he h hs hi hg n x).symm

include hc in
set_option maxHeartbeats 600000 in
theorem base (a z : Line (κ → ℝ)) (hz : ∀ n, z n = U s e (a n))
    (ha : ∀ j ≤ (0:ℤ), a j = 0) :
    Stream.coordinate X.m z = Coordinate.spin s p (Stream.coordinate X.m a) := by
  refine exchange X.m (push negative) (U s e) (advance X.h) ?_
    (receive X s e he hr h hs hi hg) a z hz (Acceleration.model X).finite _
    (Coordinate.equivariant X s he h hs hi hg) ha
  intro y
  rw [column s e he hc]
  exact congrArg (X.c.column η) (inverse s e he hc hr hg (h.real_dual X.valid X.m.control.dual') y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
