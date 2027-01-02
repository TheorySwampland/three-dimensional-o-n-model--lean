module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Certified
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Reading

/-! Keep the original gates and the clipped exterior together with the expansion. Only the clipped observation is propagated down the relay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Baseline Measured late table)
open Relay.Clock (Fund Budget)
open Relay.Layout (Context Readout)
open Relay.Relative (Certificate)
open PowerSeries (coeff)
open Real (exp)
open scoped Classical Topology

set_option maxRecDepth 6144
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N J j B n L L₀ Lmin n₀ D C l k s T : ℕ} {R ρ r : Spacing}
    {Λ : FieldLaw 2} {w : ℝ} {b : Book κ} [FiniteDimensional ℝ (low Λ b.base w)]
    {θ η A₀ C₀ b₀ ε G Z D₀ σ β H A₂ M ξ τ₀ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {p : Site} {a : Fund ν b D₀ A₀ C₀ b₀ B} {t : Budget a.u k l 2 σ}
    {e : OrthonormalBasis κ ℝ (low Λ b.base w)}

variable {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {h : Context K N J B n p R ρ F b ε r} {α : Sensor A 0 L}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction}
    {Q : TreeJet.Model (↥(Layout.domain m J) → A)}
    {lab : Fin 2 → A → ℝ} {x y : X} {hl : j^2 ≤ J^2} {hj : 1 ≤ J}

open Trace.Dilate (Certified)
open TreeJet (report)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)

variable {I : Type} [Fintype I] {T₀ : TreeJet.Kernel (↥(Layout.domain m J) → A) I}
    {v : I → Direction} {Y₀ : Direction} {E₁ W δ E₂ H₀ M₀ : ℝ} {d m₁ M₁ : ℕ} {t₁ : ℤ}
    {g : ℕ} {σ₁ P₁ : ℝ} {points : List Signal.Mark} {hb₀ : Baseline U s (-(j:ℤ))}

open Survey (shell thickness)
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)

local notation "T₁" => Survey.panel K (shell m g (thickness 4 j)) lab points
local notation "Q₁" => TreeJet.table (U := U) (s := s) (n := -(j:ℤ)) hb₀ (Layout.domain m J) x
local notation "Y₁" => Lag.Puncture.magnetic T₁ U s j (V s j) x y p
local notation "Z₁" => Relay.Layout.height R (Relay.Layout.level F.ratio r n)
local notation "μ₁" => ((B:ℝ)^3*a.a.r)
local notation "V₁" => Potential.Posterior.crop hl (V s j x y)
local notation "X₁" => Record.signal h Q₁ k σ V₁
variable (c : Certified a t hν h α e (TreeJet.table (U := U) (s := s) (n := -(j:ℤ)) hb₀ (Layout.domain m J) x)
      lab U V s j hl x C D n₀ θ Z G β H A₂ M hj)
local notation "S₁" => h.system Q₁ c.f₁ c.g₁
variable {hS : Survey.sites K (shell m g (thickness 4 j)) points ⊆ Layout.domain m J}
    {hv₀ : StatisticalMechanics.move p (box (j^2)) ⊆ Layout.domain m J}
    {E₀ : ℝ}

structure Retention {S : Finset Site} (K : Channel (width m) A)
    (Q : TreeJet.Model (↥S → A)) (U : Set Site) (j k : ℕ) (b₁ b₂ b₃ : ℝ)
    (P R H : ((↥S → A) → Direction) → Prop) where
  I : Type
  [finite : Fintype I]
  kernel : TreeJet.Kernel (↥S → A) I
  original : I → Direction
  value : I → Direction
  located : TreeJet.Entry.Bundle K j (j*TreeJet.Entry.cost 1 j) U kernel
  preserved : P (report kernel original)
  price : ∀ i, testNorm k 1 (value i) ≤ b₁
  clip : ∀ Y, BoundedJet (baseline Q) k 4 b₂ Y →
    testNorm k 1 (Q.law (report kernel original * Y) -
      Q.law (report kernel value * Y)) ≤ b₃
  bound : R (report kernel value)
  result : H (report kernel value)

abbrev Exterior
    (hS : Survey.sites K (shell m g (thickness 4 j)) points ⊆ Layout.domain m J)
    (σ₁ W E₁ P₁ E₀ : ℝ) (M₁ m₁ : ℕ) (t₁ : ℤ) : Type 1 :=
  Retention (S := Layout.domain m J) K Q₁ (StatisticalMechanics.move p (box Z₁) : Set Site)ᶜ j k
    (exp (E₁*W+σ*j)) (exp (P₁*j)) (exp (-(M₁:ℝ)*j))
    (Lag.Puncture.Middle.Preserved hb₀ hS lab x σ₁ W p)
    (fun O => ∀ q ≤ k, Estimate S₁ B r.val (remove Q₁ O) X₁ n q μ₁
      (allowance E₁ W * exp (4*σ*J)))
    (fun O => Approximation F S₁ B r.val (remove Q₁ O) X₁ Y₁ j n m₁ k t₁ E₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
