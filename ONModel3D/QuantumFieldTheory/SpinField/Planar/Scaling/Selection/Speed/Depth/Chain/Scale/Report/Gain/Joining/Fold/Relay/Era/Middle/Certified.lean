module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Zone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Era.Dilated.Certified

/-! Compare a real insertion with the short convolution on its own centered high system, uniformly in the report kernel and in every retained degree. -/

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
set_option maxHeartbeats 450000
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
    (c : Certified a t hν h α e Q lab U V s j hl x C D n₀ θ Z G β H A₂ M hj)

local notation "S₁" => h.system Q c.f₁ c.g₁
local notation "V₁" => Potential.Posterior.crop hl (V s j x y)
local notation "X₁" => Record.signal h Q k σ V₁
local notation "r₁" => Relay.Layout.height R (Relay.Layout.level F.ratio r n)
local notation "μ₁" => ((B:ℝ)^3*a.a.r)
local notation "E₄" => 2*exp (-1*j) + exp (overhead F E₁ E₂ * W)*μ₁^m₁


theorem certified (hy : ‖y‖ ≤ 1)
    (hu : Trace.Dilate.Schedule a t m N J G Z β H A₂ M)
    (hb : ∀ i ≤ n, ∀ z o, o ≤ k →
      |Lag.Axis.observable b (fun s j u => Lag.insertMarked lab U s j u (V s j)) s j
        (Layout.level F.ratio r i) z x y o| ≤ exp (σ*J))
    (hσ : 0 < σ) (hj₀ : j ≤ J)
    (u : TreeJet.Entry.Bundle K j (j * TreeJet.Entry.cost 1 j)
      (StatisticalMechanics.move p (box r₁) : Set Site)ᶜ T₀)
    (hv : ∀ i, testNorm k 1 (v i) ≤ exp (E₁*W+δ*j))
    (hl₀ : J+n ≤ l*J) (hf : Funded (Record.ticket (a := a) t) d B J σ)
    (hr : r.val ≤ B*(J:ℝ)^d) (hW : 0 ≤ W) (hE : 0 ≤ E₁) (hp : (E₁+3)*W ≤ J)
    (hδ : δ*j ≤ W) (hs : σ*J ≤ W) (hχ : 3+Layout.precision a.u ≤ exp W)
    (hc : Era.charge κ k μ₁ ≤ exp W) (hμ : 0 < μ₁)
    (hv₁ : (t₁.natAbs:ℝ) ≤ E₂*W) (hr₁ : r.val*(B:ℝ)^n = F.period^t₁*F.period^j)
    (hm : m₁ ≤ n) (hM : 3*Real.log F.period+1 ≤ M₁) (hP : M₁ ≤ M₀)
    (hV : StatisticalMechanics.move p (box (j^2)) ⊆ Layout.domain m J)
    (hH : 1 ≤ H₀) (ht : Epoch.Returns Q k V₁ σ H₀ M₀)
    (he : testNorm k 1 (Y₀-Q.law (report T₀ v * Relay.center Q (V s j x y ∘ crop hV))) ≤
      exp (-(M₁:ℝ)*j)) :
    (∀ q ≤ k, Estimate S₁ B r.val (remove Q (report T₀ v)) X₁ n q μ₁
      (allowance E₁ W * exp (4*σ*J))) ∧
    Approximation F S₁ B r.val (remove Q (report T₀ v)) X₁ Y₀ j n m₁ k t₁ E₄ := by
  have ha := measured (a := a) (t := t) (hj := hj) (g₁ := c.g) (V := V₁)
    (Q := Q) (v := v) (E₁ := E₁) (δ := δ) (W := W) (G := G) (Z := Z)
    c.measured hσ hj₀ u (zone h).1 hv hl₀ hu.timely hf hr hW hE hp hδ hs hχ
    (c.bound hu y hy hb)
  have hi := restore (h := h) (Q := Q) (V := V s j x y) (v := v) (Y := Y₀)
    (σ := σ) (M := M₀) (k := k) (E₀ := exp (-(M₁:ℝ)*j)) hj₀ hV u hW hδ hp hH hv he ht
  exact ⟨ha,finite (S := S₁) (O := remove Q (report T₀ v)) (X := X₁) (Y := Y₀)
    (B := B) (R := r.val) (n := n) (M := M₁) (P := M₀) F hv₁ hr₁ hμ a.decay hm hj₀ hM hP hE hW hσ hs hc ha hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
