module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Retain the same field, menu, gate and measured table at each physical transition. -/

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

structure Certificate (t : Fee κ) (hν : IsFreeBoundaryState betaChi t.ν)
    (h : Context K N j B n p R ρ F t.book ε r)
    (P : Sensor A 0 L) (Q : Model (↥(Layout.domain m j) → A))
    (f : ℕ → Readout A Direction m N j ρ) (g : ℕ → Readout A ℝ m N j ρ)
    (e : OrthonormalBasis κ ℝ (low Λ Δ w)) (D n₀ : ℕ) (θ A₀ C b₀ δ : ℝ) : Prop where
  measured : Measured P t.ν Q
  repeated : Repeated L P.read
  quiet : Restore.Passive h.interior P j θ
  resolves : Resolution t.ν j N n₀ θ
  threshold : n₀ ≤ wall L B R r 0
  residual : exp (-((j:ℝ)^2)) ≤ t.η
  budget : TreeJet.Layout.budget m N ≤ D
  precision : t.η ≤ Layout.precision t.u
  first : Transferable K D j t.k t.r t.u.δ t.η Q
  second : Transferable K D j t.k t.r t.u.γ t.η Q
  stable : StableLaw K D j t.k t.r (Layout.precision t.u) t.η Q
  leg : ∀ i < n, Layout.Leg p t.book.unit (Layout.level F.ratio r i) (f i) (g i) t.D
    (Layout.precision t.u) t.k t.r
  shift : t.A₀ = A₀+1
  increase : t.C₀ = C+1
  nonneg : 0 ≤ C
  slack : Slack κ t.u.M₀ A₀ C b₀ B t.q δ (Layout.precision t.u)
  negligible : t.u.H*(t.u.Z*t.η*t.u.cap) ≤ δ/2
  height : ∀ i < n, Height.Effective e t.ν A₀ C b₀ B (wall L B R r i)
    (Short.inner hν R t.book.unit t.book.base t.book.left (wall L B R r i))
    (Short.outer hν R t.book.unit t.book.base t.book.right (wall L B R r i))
  accuracy : ∀ i (hi : i < n), Accuracy t.ν P (center 0 L p)
    (Short.inner hν R t.book.unit t.book.base t.book.left (wall L B R r i))
    (Short.outer hν R t.book.unit t.book.base t.book.right (wall L B R r i))
    (h.inside hi.le (f i) (g i)) (h.outside hi.le (f i) (g i)) (δ/2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
