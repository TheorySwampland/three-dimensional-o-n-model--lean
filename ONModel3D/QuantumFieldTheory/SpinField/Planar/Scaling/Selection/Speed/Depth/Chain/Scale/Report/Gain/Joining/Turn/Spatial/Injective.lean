module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Counter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Lowering
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Magnetic
import Mathlib.Tactic.Linarith

/-! The probes on all words separate the low band. This uses the genuine magnetic compression against every delayed exterior reader, followed by the exact projected right inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted

open Network Network.Flow Acceleration
open Network.Eliminate (low)
open Slot (Mass Line)
open Calibration.High (Supply)
open Calibration.Symmetry
open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Acceleration.Support (Space)
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X : Supply κ Q Δ p d u η)
open Letter.Period.Magnetic.Report (vacuum colors Grading)
open Letter.Period.Magnetic.Initial.Place (Substitute)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Menu (Signal Column)
open Chart.Child (against magnetic_cover word clearance)
open Finset

variable {m j i b k ℓ : ℕ} {C T σ : ℝ} {A : Type} [Fintype A]
    {s : Signal A X.F u Δ σ} {h : Slot.Room X.F u θ (X.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X s h hw (Slot.scale X.F ℓ).val m j i b k C T)
    (D : Grading X.F m)
local notation "r₀" => Subtype.val (Slot.scale X.F ℓ)


omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem smaller_cover {F : Frame κ} {r : ℝ} {W : Flow.Family}
    (ho : Cube.Cover F u W) (hr : r ≤ u) : Cube.Cover F r W := by
  refine ⟨ho.valid,fun i => ?_⟩
  rcases ho.away i with (h₁|h₁)|h₁
  · exact .inl (.inl ((add_le_add_left hr _).trans h₁))
  · exact .inl (.inr (by linarith only [h₁,hr]))
  exact .inr (by linarith only [h₁,hr])

include D in
set_option maxHeartbeats 1200000 in
theorem separating
    (hi : Invariant X.F (Flow.value X.F.cost X.F.period_pos X.o θ.width))
    (hv : r₀/2 < 1/2)
    (hY : ∑ a, s.input b a = vacuum X.F u θ)
    (hz : Mark.Orbit.project (colors s.mark (s.input b)) = colors s.mark (s.input b))
    (hl : Substitute h X.o s.R)
    (hgap : ∀ c, clearance X.F r₀ m j i (X.F.ends.inner c))
    (he : r₀/(width m:ℝ)*X.F.ratio.val^k = (Slot.scale X.F i).val) (hk : k ≠ 0)
    (x : low Q Δ p) (hx : ∀ w, z.Y.probe w x = 0) : x = 0 := by
  have hi' : Invariant X.F (Flow.value X.F.cost X.F.period_pos X.o η.width) := by
    rw [X.stable η,← X.stable θ]
    exact hi
  refine (z.Y.right x).symm.trans ((query_same X hi' (y := 0) ?_).trans (map_zero _))
  intro W hW
  rw [map_zero,z.price,lower_probe X hw _ hv]
  let O := against ℓ X.h.fit.one θ X.o hv W
  let Q₀ := word ℓ D h.upper h.fit.one θ (s.input b)
  have hm (c) := magnetic_cover ℓ D θ s X.o hi hv (smaller_cover hW (z.size.allow X.h))
    h z.size (z.fits c) (hgap c) he hk hl hY hz
  have h₀ := z.test (fun w => O (Q₀ w)) O hm x
  simpa only [hx,mul_zero,sum_const_zero] using h₀.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted
end
