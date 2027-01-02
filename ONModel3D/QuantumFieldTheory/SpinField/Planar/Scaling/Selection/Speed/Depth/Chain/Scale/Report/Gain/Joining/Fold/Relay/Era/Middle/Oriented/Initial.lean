module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Oriented.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Oriented.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Oriented.Signal

/-! Charge the exact two-point density and its centered insertion before projecting any retained column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented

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
set_option maxHeartbeats 2200000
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
    {O O₀ : (↥(Layout.domain m J) → A) → Direction}

local notation "S₁" => h.system Q c.f₁ c.g₁
local notation "Z₁" => Layout.height R (Layout.level F.ratio r n)
local notation "U₁" => (StatisticalMechanics.move p (box Z₁) : Set Site)
local notation "K₁" => t.fee (Arm.test σ k J) J hj
local notation "H₁" => exp (heightPrice a C l * j)


local notation "R₁" => report T₀ v
local notation "V₁" => Potential.Posterior.crop hl (V s j x y)
local notation "X₁" => Record.signal h Q k σ V₁
local notation "μ₁" => ((B:ℝ)^3*a.a.r)
local notation "e₁" => exp (-((M₁:ℝ)+1)*j)

theorem initial_pair (hy : ‖y‖ ≤ 1)
    (hu : Trace.Dilate.Schedule a t m N J G Z β H A₂ M)
    (hb : ∀ i ≤ n, ∀ z o, o ≤ k →
      |Lag.Axis.observable b (fun s j u => Lag.insertMarked lab U s j u (V s j)) s j
        (Layout.level F.ratio r i) z x y o| ≤ exp (σ*J))
    (hN : 2 ≤ N) (u : TreeJet.Entry.Bundle K J (2*TreeJet.Entry.cost 2 J) U₁ᶜ T₀)
    (hv : ∀ i, testNorm k 1 (v i) ≤ exp (E₁*W+σ*j))
    (hl₀ : J+n ≤ l*J) (hf : Reserve F a t C j J d m₁ E₁ E₂ W M₀)
    (hr : r.val ≤ B*(J:ℝ)^d) (hμ : 0 < μ₁)
    (hv₁ : (t₁.natAbs:ℝ) ≤ E₂*W) (hr₁ : r.val*(B:ℝ)^n = F.period^t₁*F.period^j)
    (hm : m₁ ≤ n) (hM : 3*Real.log F.period+1 ≤ M₁)
    (ht : Agrees Q k U₁ H₁ e₁ O R₁)
    (he : testNorm k 1 (Y₀-Q.law (O*X₁)) ≤ e₁) :
    Rated S₁ K₁ (h.plan.panel h.interior α n) 1 k (price K₁ 1) 1 ∧
    (∀ q ≤ k, Estimate S₁ B r.val (remove Q R₁) X₁ n q μ₁
      (allowance E₁ W * exp (4*σ*J))) ∧
    Approximation F S₁ B r.val (remove Q R₁) X₁ Y₀ j n m₁ k t₁ M₀ := by
  have hp := hf.price
  have hh : 2 ≤ J := (by decide : 2 ≤ 7).trans hf.large
  obtain ⟨ho,ha⟩ := charges (a := a) (t := t) (hj := hj) (g₁ := c.g) (V := V₁)
    (Q := Q) (v := v) (E₁ := E₁) (δ := σ) (W := W) (G := G) (Z := Z)
    c.measured hp.positive hN hh u hv hl₀ hu.timely hf.fund hr hp.room hp.extent
    hp.small hp.original hp.dilated hp.growth (c.bound hu y hy hb)
  have hguard := signal_guard (a := a) (t := t) (hj := hj)
    c.measured hp.positive hf.period.2.le hf.large V₁
  have hz := tested hp.unit ht (hguard.mono (Set.Subset.refl _)
    (initial_price a l hf.length)) he
  have hi : testNorm k 1 (Y₀-Q.law (remove Q R₁ * X₁)) ≤
      exp (-(M₁:ℝ)*j)+exp (-(M₁:ℝ)*J) := by
    rw [Record.signal,unchanged]
    exact hz.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  have hm₁ := finite (S := S₁) (O := remove Q R₁) (X := X₁) (Y := Y₀)
    (B := B) (R := r.val) (n := n) (M := M₁) (P := (M₁:ℝ)) F hv₁ hr₁ hμ a.decay
    hm hf.original hM le_rfl hp.extent hp.room hp.positive hp.dilated hp.column ha hi
  exact ⟨ho,ha,fun q hq => (hm₁ q hq).trans hp.paid⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented
end
