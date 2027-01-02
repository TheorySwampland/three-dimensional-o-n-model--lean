module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Prepared.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Prepared.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Sequence

/-! Use the physical sequence and its initial segment at the same initial width.
The two projected systems include precisely the same physical derivative
at each common step, with the magnetic channel's scalar normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Filter
open scoped Topology Classical
open Network Network.Flow
open Calibration.High (Supply)
open Network.Eliminate (low)
open Network.Flow.Slot (Mass dimension)
open QFTInfra.Foundation (Point)
open Tower Channel
open Footprint Registration
open Mark.Orbit (push)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Atlas (Cell)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u θ : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η}
    {sp : Spectrum Q Δ} {hp : 0 ≤ p}
    {F : Frame κ} {M : Model F} {μ₀ : ℝ}
    {kit : Atlas.Column.Kit X.F u Δ η} {f : Atlas.Column.Selected X kit}
    {j : SeedPair M sp f μ₀} {ev : Coordinate.Even X}
    {n m b : ℕ} {R K H D c C k e σ : ℝ} {v : Table.Map X.F.Tone}

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "Z" => Table.Map X.F.Tone
local notation "d₀" => Coordinate.graph X sp ev
local notation "a₀" => Channel.center X sp ev
local notation "o₀" => Channel.full X sp ev
local notation "a₁" => Channel.minus X sp ev
local notation "f₀" => Measured.positive X sp hp a₀ o₀ j
local notation "f₁" => Measured.magnetic X sp hp a₁ j
local notation "h₊" => (show (1:ℝ)^2 = 1 by norm_num)
local notation "h₋" => (show (-1:ℝ)^2 = 1 by norm_num)

open Pressure.Grid (canvas)
open Pressure.Grid.Orbit (spatial Step)
open Reference.Intermediate (stop)

variable {a : ℝ} {ha : 0 ≤ a} {k₀ : ℕ} {B₀ p₀ δ R₀ Z₀ H₀ L₀ C₀ : ℝ}
    (s : Atlas.Resolution) (N : ℕ)
    (q : ∀ i : Fin N, Step M (Mass X.F u) (low Q Δ p) (s.width (N-i.succ.val))
      s.b ha k₀ c D B₀ p₀ δ R₀ Z₀ H₀ L₀ C₀)

local notation "raw" => Coupling.spin (F' := X.F) (u := u)
local notation "sign" => Coupling.spin.toContinuousLinearEquiv.toContinuousLinearMap

variable {μ τ : ℝ} {g : Arm.Geometry M μ} {he : μ = 4*M.radius}
    {s₀ : Critical.Spacing} {cost : ℝ}
    {r : Cost (1+reserve X sp hp j ev)}
    (mesh : Patch.Mesh M μ (s.width N))
    (w : Prepared X sp hp j ev g he s₀ cost r θ C s.b n v e)

local notation "start" => Coupling.start j g he mesh (dimension X.o η v) ha
local notation "K₁" => Coupling.coefficient X (Coupling.sectionMap X sp) M μ cost s₀ C
local notation "H₁" => reserve X sp hp j ev
local notation "k₁" => (1+H₁)

include w in
theorem paths (hd : 3 ≤ d) (hθ : 0 ≤ θ) (ht : τ ∈ Set.Icc (0:ℝ) (Real.log 2))
    (hb : Stride r s.b M.exponent p₀ D δ μ σ d)
    (ho : Stride r s.b M.exponent p₀ D δ μ σ (3+4*θ))
    (hq : Certified s N q v (n+1) K₁ μ) :
    Nonempty (Solution ha (Tower.Path.full s N r.small) (s.center N)
      (split o₀ h₊) (evenBand sp hp).push start (transition s N q)
      f₀ v k₁ H₁ r.K σ e 1 sign (Coordinate.spin sp p)) ∧
    Nonempty (Solution ha (Tower.Path.first s N r.small ht.2) (s.center N)
      (split a₁ h₋) (oddInput sp hp) start
      (fun i => transition s N q (take s N i)) f₁ v k₁ H₁ r.K σ e
      (Channel.factor X (n+1) v) sign (Coordinate.spin sp p)) := by
  constructor
  · exact Prepared.even (s.center N) (Tower.Path.full s N r.small) q mesh w hd hb
      (by norm_num) ⟨le_rfl,Real.log_nonneg (by norm_num)⟩
      hq.recorded hq.mirror hq.internal
  exact Prepared.odd (s.center N) (Tower.Path.first s N r.small ht.2)
    (fun i => q (take s N i)) mesh w hθ ho (s.pos N) ht
    (fun i => hq.recorded (take s N i)) (fun i => hq.mirror (take s N i))
    (fun i => hq.internal (take s N i))

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
