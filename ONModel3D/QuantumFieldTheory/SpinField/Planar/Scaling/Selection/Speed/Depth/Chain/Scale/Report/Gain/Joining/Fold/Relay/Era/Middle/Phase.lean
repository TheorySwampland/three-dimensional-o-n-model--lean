module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Cap

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Restored

/-! At all retained degrees move the lower column to its signed phase while restoring the exterior on the same measured system. -/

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

open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)

local notation "T₁" => Survey.panel K (Survey.shell m g (Survey.thickness 4 j)) lab points
local notation "Q₁" => TreeJet.table (U := U) (s := s) (n := -(j:ℤ)) hb₀ (Layout.domain m J) x
local notation "Y₁" => Lag.Puncture.magnetic T₁ U s j (V s j) x y p
local notation "Z₁" => Relay.Layout.height R (Relay.Layout.level F.ratio r n)
local notation "μ₁" => ((B:ℝ)^3*a.a.r)
local notation "V₁" => Potential.Posterior.crop hl (V s j x y)
local notation "X₁" => Record.signal h Q₁ k σ V₁
variable (c : Certified a t hν h α e (TreeJet.table (U := U) (s := s) (n := -(j:ℤ)) hb₀ (Layout.domain m J) x)
      lab U V s j hl x C D n₀ θ Z G β H A₂ M hj)
local notation "S₁" => h.system Q₁ c.f₁ c.g₁
variable {hS : Survey.sites K (Survey.shell m g (Survey.thickness 4 j)) points ⊆ Layout.domain m J}
    {hv₀ : StatisticalMechanics.move p (box (j^2)) ⊆ Layout.domain m J}

attribute [local instance] Retention.finite

variable {Y : (↥(Layout.domain m J) → A) → Direction} {M₂ : ℕ}

local notation "U₁" => (StatisticalMechanics.move p (box Z₁) : Set Site)
local notation "H₁" => exp (testPrice a C l * j)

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

theorem phase_read (o : Exterior (hb₀ := hb₀) (y := y) (x := x) (hl := hl) (hj := hj) c hS σ₁ W₂ E₁ (testPrice a C l) e₂ M₁ m₁ t₁)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hr : Restored w₁ b B₂ I₁ R₂ P₂ E₁ E₂ k M₃ s j)
    (u : Reserve F a t C j J d m₁ E₁ E₂ W₂ e₂) (hμ : 0 < μ₁)
    (hB : 1 ≤ B) (hn : n ≤ J) (hl₀ : J+n ≤ l*J)
    (hM : request C 1 B ≤ M₁) (hm : m₁ ≤ n) (ha : 1 ≤ M)
    (hv : (t₁.natAbs:ℝ) ≤ E₂*W₂) (hpos : r.val*F.ratio.val^n = F.period^t₁*F.period^j)
    (he : Agrees Q₁ k U₁ H₁ (exp (-(M₁:ℝ)*j)) (report o.kernel o.original) Y) :
    Middle.Integral.Capped F E₁ E₂ W₂ e₂ j k Y₁ ∧
    ∀ q ≤ k, |coeff q (PowerSeries.C ((F.period^j)^3) * Y₁) -
      ((F.period^t₁)^3)⁻¹ * recent (arm S₁ B (remove Q₁ Y) n)
        (spread B₂ R₂ P₂ s t₁ x y) m₁ q| ≤ w₁ s^M₃ := by
  have hc (i : ℕ) (hi : i < n) (z : κ) (q : ℕ) (hq : q ≤ k) :
      |coeff q ((S₁).column B r.val X₁ i z) -
        Lag.Axis.observable b I₁ s j (Layout.level F.ratio r i) z x y q| ≤ exp (-1*(j:ℝ)) := by
    rw [System.column,System.row,h.system_terminal Q₁ c.f₁ c.g₁ hi.le]
    refine (c.price y hy i hi.le z q hq).trans ?_
    rw [Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
    exact mul_le_mul ha (Nat.cast_le.mpr u.original) (Nat.cast_nonneg _) (zero_le_one.trans ha)
  refine ⟨Middle.Integral.cap u.price hμ a.decay hm hv o.bound o.result,?_⟩
  refine hr x hx y hy S₁ B r (remove Q₁ (report o.kernel o.value)) (remove Q₁ Y) X₁
    Y₁ n m₁ t₁ hμ.le a.decay hm hv hpos u.price hc o.bound o.result (le_refl 1) ?_
  intro i hi z q hq
  exact recover c o u.period u.original u.length hB hn hl₀ u.fund u.mass u.card hM he
    i ((Nat.succ_le_of_lt hi).trans hm) z hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
