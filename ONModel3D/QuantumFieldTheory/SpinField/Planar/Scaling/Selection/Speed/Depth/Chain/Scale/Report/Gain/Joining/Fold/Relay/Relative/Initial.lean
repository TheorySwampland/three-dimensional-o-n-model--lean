module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.First
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Resolve the first microcell on the same finite table as every later measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open TreeJet (Kernel Model Measured Residual Transferable StableLaw)
open Network
open Network.Eliminate (low)
open Relay.Layout (Context Readout wall level precision Leg)
open Real (exp)
open scoped Classical Topology Matrix

attribute [local instance] Panel.finite
set_option maxRecDepth 4096
set_option maxHeartbeats 1750000

variable {A κ : Type} [Fintype A] [Nonempty A] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N j B n i L n₀ D : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)} {δ θ A₀ C b₀ ε : ℝ}
    {F : Flow.Frame κ} {t : Fee κ} {hν : IsFreeBoundaryState betaChi t.ν}
    {h : Context K N j B n p R ρ F t.book ε r}
    {P : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {f : ℕ → Readout A Direction m N j ρ} {g : ℕ → Readout A ℝ m N j ρ}

local notation "Y" => h.plan.panel h.interior P
local notation "χ" => precision t.u
local notation "S₀" => h.system Q f g

open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)

namespace Certificate

variable (c : Certificate t hν h P Q f g e D n₀ θ A₀ C b₀ δ)
include c

omit c [DecidableEq κ] in
theorem small (t : Fee κ) : Layout.precision t.u ≤ 1 := (Layout.precision_le t.u).trans
  (t.u.tuning.narrow.2.trans (by norm_num))

omit [Nonempty A] [DecidableEq κ] in
theorem first_faithful :
    Q.Faithful (Y 0).kernel t.k t.r χ t.η := by
  have y := h.plan.zone 0 (Nat.zero_le _)
  exact Truncate.sparse y.placed y.inserted c.budget c.stable

omit c [Nonempty A] [Fintype κ] [DecidableEq κ] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem accessible {b : Flow.Mark.Book κ} (h : Context K N j B n p R ρ F b ε r) :
    Layout.initial p j ⊆ Layout.domain m j := by
  have y := h.plan.zone 0 (Nat.zero_le _)
  exact y.placed.fits (y.placed.initial_inside y.inserted)

end Certificate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
