module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Rung

/-! Use a single dilated measurement for every degree of the original punctured observable. -/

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
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N J j B n L L₀ Lmin n₀ D C l k s T : ℕ} {R ρ r : Spacing}
    {Λ : FieldLaw 2} {w : ℝ} {b : Book κ} [FiniteDimensional ℝ (low Λ b.base w)]
    {θ η A₀ C₀ b₀ ε G Z D₀ σ β H A₂ M ξ τ₀ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {p : Site} {a : Fund ν b D₀ A₀ C₀ b₀ B} {t : Budget a.u k 2 2 σ}
    {e : OrthonormalBasis κ ℝ (low Λ b.base w)}

variable {d₁ m₂ : ℕ} {v₀ : ℤ} (u : Segment F d₁ j J m₂ v₀)

variable {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {h : Context K N J B u.n p R ρ F b ε u.entrance} {α : Sensor A 0 L}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction}
    {Q : TreeJet.Model (↥(Layout.domain m J) → A)}
    {lab : Fin 2 → A → ℝ} {x y : X} {hl : j^2 ≤ J^2} {hj : 1 ≤ J}

open Trace.Dilate (Certified)
open TreeJet (report)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)

variable {I : Type} [Fintype I] {T₀ : TreeJet.Kernel (↥(Layout.domain m J) → A) I}
    {v : I → Direction} {Y₀ : Direction} {E₁ W δ E₂ H₀ M₀ : ℝ} {d m₁ M₁ : ℕ} {t₁ : ℤ}
    {g : ℕ} {σ₁ P₁ : ℝ} {points : List Signal.Mark} {hb₀ : Baseline U s (-(j:ℤ))}

open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)

local notation "T₁" => Survey.panel K (Survey.shell m g (Survey.thickness 4 j)) lab points
local notation "Q₁" => TreeJet.table (U := U) (s := s) (n := -(j:ℤ)) hb₀ (Layout.domain m J) x
local notation "Y₁" => Lag.Puncture.magnetic T₁ U s j (V s j) x y p
local notation "Z₁" => Relay.Layout.height R (Relay.Layout.level F.ratio u.entrance u.n)
local notation "μ₁" => ((B:ℝ)^3*a.a.r)
local notation "V₁" => Potential.Posterior.crop hl (V s j x y)
local notation "X₁" => Record.signal h Q₁ k σ V₁
variable (c : Certified a t hν h α e (TreeJet.table (U := U) (s := s) (n := -(j:ℤ)) hb₀ (Layout.domain m J) x)
      lab U V s j hl x C D n₀ θ Z G β H A₂ M hj)
local notation "S₁" => h.system Q₁ c.f₁ c.g₁
variable {hS : Survey.sites K (Survey.shell m g (Survey.thickness 4 j)) points ⊆ Layout.domain m J}
    {hv₀ : StatisticalMechanics.move p (box (j^2)) ⊆ Layout.domain m J}

variable {Y : (↥(Layout.domain m J) → A) → Direction} {M₂ : ℕ}

local notation "U₁" => (StatisticalMechanics.move p (box Z₁) : Set Site)
local notation "H₁" => exp (testPrice a C 2 * j)

open Density.Phase (spread Restored)
open Selection.Path.Series (Family)
open Meet.Resolvent (Sequence)
variable {ι : Type} [Fintype ι] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r₀ : ℕ} {T₂ : Flow.Tuning κ} {τ₁ : F.Tables} {π₀ : Flow.Family → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B₂ : F.Solvable ι T₂ r₀ τ₁ π₀} {w₁ : ℕ → ℝ}
    {R₂ : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {P₂ : Family ℕ X (X →L[ℝ] (ι → ℝ))} {M₃ : ℕ}

local notation "W₂" => Meet.window w₁ s
local notation "e₂" => w₁ s^(M₃+2)
local notation "I₁" => fun i t w => Lag.insertMarked lab U i t w (V i t)

local notation "M₄" => demand F B C 1

theorem Segment.assured (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hu : Trace.Dilate.Schedule a t m N J G Z β H A₂ M)
    (hr : Restored w₁ b B₂ I₁ R₂ P₂ E₁ E₂ k M₃ s j)
    (hc : Columns F b I₁ d₁ s j J k σ)
    (hf : Reserve F a t C j J d₁ m₂ E₁ E₂ W₂ e₂) (hμ : 0 < μ₁)
    (hv : (v₀.natAbs:ℝ) ≤ E₂*W₂)
    (hM : 1 ≤ M) (hP : (M₄:ℝ) ≤ M) (hh : 1 ≤ H₀)
    (ht : Epoch.Returns Q₁ k V₁ σ H₀ (Trace.Column.accuracy m σ (M+1)))
    (ho : Lag.Puncture.Middle.Reading hb₀ hS lab hv₀ (V s j) x y σ₁ W₂ E₁ σ (testPrice a C 2) Z₁ k M₄)
    (he : ∀ O, Lag.Puncture.Middle.Preserved hb₀ hS lab x σ₁ W₂ p O →
      Agrees Q₁ k U₁ H₁ (exp (-(M₄:ℝ)*j)) O Y) :
    Middle.Integral.Capped F E₁ E₂ W₂ e₂ j k Y₁ ∧
    ∀ q ≤ k, |coeff q (PowerSeries.C ((F.period^j)^3) * Y₁) -
      ((F.period^v₀)^3)⁻¹ * recent (arm S₁ B (remove Q₁ Y) u.n)
        (spread B₂ R₂ P₂ s v₀ x y) m₂ q| ≤ w₁ s^M₃ := by
  have hl : J+u.n ≤ 2*J := by have := u.cut.length; omega
  have hB : 1 ≤ B := Nat.cast_pos.mp (F.ratio.property.trans_eq h.plan.ratio)
  have hp : u.entrance.val*(B:ℝ)^u.n = F.period^v₀*F.period^j := by
    rw [← h.plan.ratio,u.label]
  have hb := u.columns hc hf.period.1 hf.original hx hy
  obtain ⟨o⟩ := delivery (E₀ := e₂) (E₂ := E₂) (t₁ := v₀) (m₁ := m₂) c hy hu hb
    hf.original ho hl hf.fund (u.upper h.plan.ratio) hμ hv hp u.keep (demand_high F B C 1)
    (hP.trans (precision m hf.period.1)) hh ht hf.price
  exact phase_read (Y := Y) c o hx hy hr hf hμ hB u.cut.length hl
    (demand_limb F B C 1) u.keep hM hv u.label (he _ o.preserved)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
