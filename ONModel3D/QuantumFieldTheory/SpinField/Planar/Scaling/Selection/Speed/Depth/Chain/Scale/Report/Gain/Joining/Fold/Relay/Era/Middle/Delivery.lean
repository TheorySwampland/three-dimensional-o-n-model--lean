module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Exterior

/-! Deliver a simultaneous exterior reading and short expansion for the magnetic part of every original word at its actual insertion cell. -/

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

theorem delivery (hy : ‖y‖ ≤ 1)
    (hu : Trace.Dilate.Schedule a t m N J G Z β H A₂ M)
    (hb : ∀ i ≤ n, ∀ z o, o ≤ k →
      |Lag.Axis.observable b (fun s j u => Lag.insertMarked lab U s j u (V s j)) s j
        (Layout.level F.ratio r i) z x y o| ≤ exp (σ*J))
    (hj₀ : j ≤ J)
    (hr₀ : Lag.Puncture.Middle.Reading hb₀ hS lab hv₀ (V s j) x y σ₁ W E₁ σ P₁ Z₁ k M₁)
    (hl₀ : J+n ≤ l*J) (hf : Funded (Record.ticket (a := a) t) d B J σ)
    (hr : r.val ≤ B*(J:ℝ)^d) (hμ : 0 < μ₁)
    (hv₁ : (t₁.natAbs:ℝ) ≤ E₂*W) (hr₁ : r.val*(B:ℝ)^n = F.period^t₁*F.period^j)
    (hm : m₁ ≤ n) (hM : 3*Real.log F.period+1 ≤ M₁) (hP : M₁ ≤ M₀)
    (hH : 1 ≤ H₀) (ht : Epoch.Returns Q₁ k V₁ σ H₀ M₀)
    (hp : Priced F μ₁ (Layout.precision a.u) E₁ E₂ W σ E₀ j J k m₁) :
    Nonempty (Exterior (hb₀ := hb₀) (y := y) (x := x) (hl := hl) (hj := hj) c hS σ₁ W E₁ P₁ E₀ M₁ m₁ t₁) := by
  obtain ⟨I,hI,T,f,v,⟨u⟩,ho,hv,hc,he⟩ := hr₀
  obtain ⟨ha,hz⟩ := certified (Q := Q₁) (v := v) (Y₀ := Y₁) (δ := σ) (E₁ := E₁)
    (W := W) (M₁ := M₁) (t₁ := t₁) (m₁ := m₁) c hy hu hb hp.positive hj₀ u hv hl₀ hf hr hp.room hp.extent
    hp.small hp.original hp.dilated hp.growth hp.column hμ hv₁ hr₁ hm hM hP hv₀ hH ht he
  exact ⟨{
    I := I
    finite := hI
    kernel := T
    original := f
    value := v
    located := u
    preserved := ho
    price := hv
    clip := hc
    bound := ha
    result := fun q hq => (hz q hq).trans hp.paid }⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
