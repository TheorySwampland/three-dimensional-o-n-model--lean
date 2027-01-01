module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Moving.Stage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Equivariance at an actual moving parameter for both arcs and the outgoing feedback. -/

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
    {v : Table.Map X.F.Tone} (t : Calibration.High.Interpret.Stamp X.h X.m.a X.o v)
    {c : κ → Label t.b.lo t.b.hi →₀ ℝ} {r : κ → Mobius.Table.Outside →₀ ℝ}
    (hc : t.b.left = averaged s.system s.orthogonal e c)
    (hr : t.b.right = averaged s.system s.orthogonal e r)
    (hs : Mark.Similar t.L) (hi : Mark.Orbit.Invariant t.b ℝ) (hk : Mark.Keeps t.L negative)

open scoped Ring
open Joint.Change (exterior)
local notation "E" => Mass X.F u
local notation "R" => exterior X.F X.h X.o v
local notation "τ" => (X.m.a*X.F.ratio.val^3)
variable (hiD : ∀ y, (X.gram v)⁻¹ʳ y = t.D y)

include hc hr hs hi hk hiD

theorem arc (n : ℕ) (x : E) : push negative (X.arc n v x) = X.arc n v (push negative x) := by
  have h := stage X s e t hc hr hs hi hk hiD x 0 0 (fun j => (map_zero (U s e)).symm) n
  simpa only [map_zero,add_zero] using h

theorem stream_arc (n : ℕ) (a a' : Line (κ → ℝ)) (ha : ∀ j, a' j = U s e (a j)) :
    push negative (Stream.arc X n v a) = Stream.arc X n v a' := by
  have h := stage X s e t hc hr hs hi hk hiD 0 a a' ha n
  simpa only [map_zero,zero_add] using h

theorem feedback (n : ℕ) (x : E) (a a' : Line (κ → ℝ)) (ha : ∀ j, a' j = U s e (a j)) :
    V s e (Stream.feedback X v n (x,a)) =
      Stream.feedback X v n (push negative x,a') :=
  step_feedback X s e t hc hr hs hi hk hiD x a a' ha n
    (stage X s e t hc hr hs hi hk hiD x a a' ha n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
