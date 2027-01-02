module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Stretch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed.Identify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure.Normal
import Mathlib.Tactic.NormNum

/-! Pair an actual input tuple with its measured exterior polynomial in physical coordinates. Dilation is canceled only after the shifted marked graph has been identified. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Critical NonGaussian Network Network.Flow MeasureTheory Finset
open Equator.Rigid (normalizedLaw normalizedKernel)
open Network.Eliminate (low)
open Acceleration.Support (Fiber)
open Letter.Period.Magnetic (N)
open Zoom (bareCost bare_high)
open Frontier.Letter.Pairing (complexity)
open Slot (price price_pos)
open Closure (pairing)
open QFTInfra.Foundation (Point)
open Recovery.Strong.Magnetic (Window info)
open scoped Classical

variable {κ : Type} {F : Frame κ} {V : Finset Site} {r α c : ℝ}
    {θ : Wide} {u : ℝ} {O : Set (Point 2)} {Q : FieldLaw 2} {Z : Field 2 → ℝ}

open Network.Mobius.Table (Mesh)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hν : IsFreeBoundaryState betaChi ν}
    {m : Mesh ν S p Q 1} {Δ d l D H q : ℝ} [FiniteDimensional ℝ (low Q Δ l)]
    {η : Wide} {X : Calibration.High.Supply κ Q Δ l d u η}
    (h : Free.Certificate hν m X D H q c)
    {ℓ : ℕ} (hs : (Slot.scale X.F ℓ).val/2 < 1/2)
    {v : Input X.F (Slot.scale X.F ℓ).val V → Field 2 → ℝ}
    (hv : ∀ w, Free.Measures hν m X D H q O ℓ
      (family X.F (Slot.scale X.F ℓ).property V w) (v w))

open Precision
open Closure (mode Evaluated)
open Reference (Reader)
open Recovery.Letter (Word)
open Letter.Period.Magnetic.Report (Grading)
open Precision.Chart.Child (word display)
open Acceleration.Support (slot)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {σ : ℝ} {k n j : ℕ} {Y : A → Slot.Mass X.F u} {T : Reader A}
    {b : Mark.Book κ} (he : X.F.ends = b.ends)
    (hr : Acts (m := j) X σ θ Y T)
    (G : Grading X.F j)
    (ho : Outside V O)
    {f : Window O} {a : ℂ}
    {g : Letter.Period.Magnetic.Initial.Layout X.F (3/8) (1/4)}
    (hp : Span X.F ℓ V k) (hc : Span.Covers f V Δ k g)

include hv in
theorem paid_square (θ : Wide) (w : Input X.F (Slot.scale X.F ℓ).val V) :
    MemLp (paid (Slot.scale X.F ℓ).property θ X.m.a v w) 2 (normalizedLaw Q).toMeasure := by
  have ht : Free.MeasuredAt hν m Δ X.k X.F.ratio.val D H q O
      (Free.data (unitFamily X.F ℓ V w)) (v w) := hv w
  exact ht.memLp.const_mul _

include h hv he hr ho in
omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem marked_component (w : Input X.F (Slot.scale X.F ℓ).val V)
    (l₀ : Fin n → Fin 2) :
    outer X.valid.fit.one g.small θ X.o ((hc.print l₀).mass g hr.admissible)
      (Slot.point θ (hp.layout.assemble (Acceleration.Support.slot ∘ w))) =
    charge θ w * pairing (normalizedLaw Q) (paid (Slot.scale X.F ℓ).property θ X.m.a v w)
      (Probe.part f.val l₀) := by
  let z := unitFamily X.F ℓ V w
  let a₀ : Fiber X.F (1/2) 1 V := ⟨z,unit_carrier X.F ℓ V w⟩
  have ht : Free.MeasuredAt hν m Δ X.k X.F.ratio.val D H q O
      (Free.data z) (v w) := hv w
  have ha := Free.measured_valid X.valid.sound a₀
  have hA : 4 ≤ X.F.protect :=
    (by norm_num : (4:ℝ) ≤ 4096).trans X.valid.fit.protect
  have hl := ho.clear hA a₀
  have hh := Mixed.identify h.raw h.probe h.estimate X.F.ratio.property ha ht hl
    hr.regular.products (compact f l₀) (support f l₀)
  have hi := integrate_stretch X.valid.geometry.conformal (h.estimate.clean _ ha)
    (hl.apart X.F.ratio.property) (Recovery.Letter.Bump.mesh k) (part f l₀) (support f l₀)
  rw [marked he g.small θ g _ hr.admissible (hc.inside l₀) hp.layout hp.avoid,
    hp.count,hp.scaled,hc.block,reading_stretch,paid_pair]
  exact congrArg (_ * ·) (hi.trans hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
