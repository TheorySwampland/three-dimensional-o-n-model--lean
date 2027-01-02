module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Delivery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Replace
import Mathlib.Tactic.Positivity

/-! Restore the uncut product, and then its original magnetic measurements, uniformly over every arm and every retained coefficient. -/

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
    {E₀ : ℝ}

attribute [local instance] Retention.finite

variable {Y : (↥(Layout.domain m J) → A) → Direction} {M₂ : ℕ}

local notation "U₁" => (StatisticalMechanics.move p (box Z₁) : Set Site)
local notation "H₁" => exp (testPrice a C l * j)

theorem recover (o : Exterior (hb₀ := hb₀) (y := y) (x := x) (hl := hl) (hj := hj) c hS σ₁ W E₁ (testPrice a C l) E₀ M₁ m₁ t₁)
    (hσ : σ ∈ Set.Ioo (0:ℝ) 1) (hj₀ : j ≤ J)
    (hJ : J = C*j) (hB : 1 ≤ B) (hn : n ≤ J) (hl₀ : J+n ≤ l*J)
    (hf : Funded (Record.ticket (a := a) t) d B J σ)
    (hb : limitPrice (Record.ticket (a := a) t) ≤ exp J)
    (hc : 20*(Fintype.card κ:ℝ) ≤ exp j)
    (hM : request C M₂ B ≤ M₁)
    (he : Agrees Q₁ k U₁ H₁ (exp (-(M₁:ℝ)*j)) (report o.kernel o.original) Y)
    (i : ℕ) (hi : i+1 ≤ n) (z : κ) {q : ℕ} (hq : q ≤ k) :
    |arm S₁ B (remove Q₁ (report o.kernel o.value)) n i z q -
      arm S₁ B (remove Q₁ Y) n i z q| ≤ exp (-(M₂:ℝ)*j) := by
  have ho := unit (a := a) (t := t) (hj := hj) c.measured hσ.1 hj₀ o.located (zone h).1
  have hj₁ : 1 ≤ exp J := Real.one_le_exp_iff.mpr (Nat.cast_nonneg _)
  have hh : 1 ≤ exp (2*J) := Real.one_le_exp_iff.mpr (by positivity)
  have hp := t.paid (Arm.test σ k J) hj (hf.price_le 1 hj₁) hh
  have hu := Set.compl_subset_compl.mp (zone h).1
  have hz := ((h.plan.before h.interior α (le_refl n)).trans
    (Finset.coe_subset.mpr Layout.nested)).trans hu
  have ht := Real.one_le_exp_iff.mpr
    (mul_nonneg (testPrice_nonneg a C l) (Nat.cast_nonneg (α := ℝ) j))
  have hd : n ≤ l*J := by omega
  exact replace c.measured.route hσ.1 hσ.2.le rfl rfl ho hp hb hd hn hi hz ht
    (testPrice_eq a l hJ).le (Nat.one_le_cast.mpr hB) hc hJ hM
    ((clipped o.clip).trans he) z hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
