module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Zone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Reading

/-! The packet kernels of both exterior forecasts can be joined to
the final panel. Their shared parent then gives a small price against
the true joint law on the larger domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Kernel Model Measured Residual Transferable StableLaw)
open Relay
open Relay.Layout (Context Readout wall precision)
open Relay.Relative (Certificate Resolution Accuracy)
open Relay.Clock (Fund Budget OnTime)
open Real (exp exp_le_exp)
open scoped Classical Topology Matrix

set_option maxRecDepth 4096
set_option maxHeartbeats 2200000

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i L n₀ D l k P s o : ℕ} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)}
    {θ A₀ C b₀ ε G Z D₀ M σ β χ H A₂ τ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {b : Book κ} {h : Context K N j B n 0 R ρ F b ε r}
    {α : Sensor A 0 L}
    {lab : Fin 2 → A → ℝ} {E : ℤ → Expansion ℕ A X} {x : X}
    {g : ℕ → Readout A ℝ m N j ρ} {a : Fund ν b D₀ A₀ C b₀ B}
    {t : Budget a.u k l M σ} {hj : 1 ≤ j}

open Recovery.Letter (Word)
open Relay.Record (signal)
variable [Nonempty A] [DecidableEq κ] [MeasurableSingletonClass A]
    {f : ℕ → Readout A Direction m N j ρ}

local notation "d₀" => t.fee (Arm.test σ k j) j hj

open TreeJet (report fare_reference)
attribute [local instance] Panel.finite
open PowerSeries (coeff)
open TreeJet (table Baseline Consistent)
open Survey (extentBox)
variable {V : Word A (j^2) → Direction} {hb : Baseline E s (-(j:ℤ))}
    {p : Exchange.Cost.Rate k}

local notation "U₀" => boundary m N j R (Layout.level F.ratio r n)
local notation "Y₀" => h.plan.panel h.interior α
local notation "Q₁" => table (U := E) (s := s) (n := -(j:ℤ)) hb (Layout.domain m j) x
local notation "S₁" => h.system Q₁ f g
variable {A₁ A₃ W : (↥(box (extentBox m j)) → A) → Direction}
    (hL : box (extentBox m j) ⊆ Layout.domain m j)
    (u : Forecast K (table hb (box (extentBox m j)) x)
      (boundary m N j R (Layout.level F.ratio r n)) p o j A₁ W)
    (v : Forecast K (table hb (box (extentBox m j)) x)
      (boundary m N j R (Layout.level F.ratio r n)) p o j A₃ W)

attribute [local instance] Forecast.finite

theorem panel_price (c : Certificate d₀ hν h α Q₁ f g e D n₀ θ A₀ C b₀ a.δ)
    (hc : Consistent E s (-(j:ℤ))) (hr : (Layout.level F.ratio r n).val ≤ (width m:ℝ)^j)
    (hσ : 0 < σ) (hl : ((P:ℝ)+1)*p.low ≤ σ) (hn : o ≤ P)
    (hp : σ ≤ p.decay/4) (hsm : Bundle.Small p P j) (hA : p.power+10 ≤ A₂)
    (hs : StableLaw K D j k (Arm.test σ k j) (precision a.u) (exp (-A₂*j)) Q₁) :
    Near.Price S₁ d₀ (Y₀ n) (output hL u - output hL v) (4*exp (-(p.decay/4)*j))
      (exp (σ*j)+exp (σ*j)) := by
  have hu := Era.Middle.stable h (le_refl n) α c.budget hs le_rfl (lift_bundle hL u.packet)
    (fun _ hz => Set.disjoint_left.mp u.remote hz)
  have hv := Era.Middle.stable h (le_refl n) α c.budget hs le_rfl (lift_bundle hL v.packet)
    (fun _ hz => Set.disjoint_left.mp v.remote hz)
  have hU := smaller (h.plan.zone n le_rfl) hr
  have he : exp (-A₂*j) ≤ p.τ j := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hA) (Nat.cast_nonneg _))
  have hy : (Y₀ n).region ⊆ U₀ := (h.plan.before h.interior α le_rfl).trans
    (Finset.coe_subset.mpr Layout.nested)
  exact near_price (R := S₁) (d := d₀) (P := Y₀ n) hL u v hc hU hσ hl hn hp hsm
    (Layout.precision_pos a.u).le (Certificate.small d₀) he rfl rfl hy
    ((Relative.uses h.plan h.interior α le_rfl).mono hy) hu.2 hv.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
