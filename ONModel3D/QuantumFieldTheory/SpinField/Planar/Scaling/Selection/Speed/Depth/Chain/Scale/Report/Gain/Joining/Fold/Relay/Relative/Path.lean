module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Sheet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Realize every finite arm as a route on the original physical domain, also when no transition is made. -/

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
local notation "W" => wall L B R r
local notation "z₀" => center 0 L p
local notation "χ" => precision t.u
local notation "E" => t.u.γ*(8*t.D+1)*t.u.cap
local notation "X₀" => Short.inner hν R (Flow.Mark.Book.unit t.book) t.book.base t.book.left
local notation "Z₀" => Short.outer hν R (Flow.Mark.Book.unit t.book) t.book.base t.book.right
local notation "S₀" => h.system Q f g

namespace Certificate

variable (c : Certificate t hν h P Q f g e D n₀ θ A₀ C b₀ δ)
include c

def passage (hi : i < n) : Pass S₀ t i (Y i) (Y (i+1)) :=
  stage h.plan h.interior P hi hν c.measured (c.indexed hi) (c.move hi)

theorem contracts (hi : i < n) (hj : 0 < i) : (c.passage hi).Contracts :=
  interior h.plan h.interior P hi hν c.measured (c.indexed hi) (c.move hi)
    (c.height i hi) c.shift c.increase c.nonneg c.slack c.negligible
    (c.accuracy i hi) (c.transfer hi) hj

def route : Route S₀ t n where
  panel := Y
  stage _ hi := c.passage hi
  valid _ hi := c.contracts hi

end Certificate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
