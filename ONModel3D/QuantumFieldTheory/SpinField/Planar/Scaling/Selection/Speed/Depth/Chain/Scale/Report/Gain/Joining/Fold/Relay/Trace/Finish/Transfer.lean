module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Finish.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Finish.Guard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Recover the requested unit-radius report after the final transition. Only the test norm and the prediction error are charged for that restoration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Finish

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor Word)
open Network.Eliminate (low)
open TreeJet (Kernel Model)
open Relay.Layout (Context Readout precision)
open Relay.Relative (Certificate)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Real (exp)
open PowerSeries (coeff)
open scoped Classical Topology

attribute [local instance] Panel.finite
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {A κ : Type} [Fintype A] [Nonempty A] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N j B n i L n₀ D : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)} {δ θ A₀ C b₀ ε σ α M H : ℝ}
    {F : Flow.Frame κ} {t : Fee κ} {hν : IsFreeBoundaryState betaChi t.ν}
    {h : Context K N j B n p R ρ F t.book ε r}
    {P : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {f : ℕ → Readout A Direction m N j ρ} {g : ℕ → Readout A ℝ m N j ρ}

local notation "Y" => h.plan.panel h.interior P
local notation "χ" => precision t.u
local notation "S₀" => h.system Q f g

open Relay.Layout (Placed wall level)
open Stress.Fixed.Construction.Mesh.Root.Block (center)
variable {d : ℕ} {u z T v : ℝ}
    {X : (↥(Layout.domain m j) → A) → Direction}

variable {k : ℕ} {L₀ : ℝ}

omit [DecidableEq κ] in
theorem transfer (c : Certificate t hν h P Q f g e D n₀ θ A₀ C b₀ δ)
    (hi : i ≤ n) (a : Placed m N j d p)
    (hd : 6*(Layout.level F.ratio r i).val ≤ d)
    (hu : 0 ≤ u) (hw : (d:ℝ)^3 ≤ u*volume B r.val i)
    (ht : t.r = Arm.test σ t.k j) (hσ : 0 < σ)
    (ha : Guard j k σ α H M t.η u L₀ t.u.M₀)
    (hv : (d:ℝ)^3*(t.η*exp (H*j)) ≤ 1)
    (hx : Output Q (Y i) t.k t.r (volume B r.val i) X
      (exp (H*j)) (exp (-(M+3)*j)) (exp (4*α*j))) :
    Reading h.interior Q P N t.k d p (exp ((H+2)*j)) (exp (-M*j)) (exp (6*α*j)) X := by
  have hy := advance c hi a hd hu hw hx
  rw [ht] at hy
  exact reading a hσ hy ha.cap ha.error (ha.large d hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Finish
end
