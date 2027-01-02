module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Cap

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Oriented.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Restored

/-! Recover the original two-point arms only after attaching the true signed low column to the same measured system. -/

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

theorem phase_pair (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hu : Trace.Dilate.Schedule a t m N J G Z β H A₂ M)
    (hb : ∀ i ≤ n, ∀ z o, o ≤ k →
      |Lag.Axis.observable b (fun s j u => Lag.insertMarked lab U s j u (V s j)) s j
        (Layout.level F.ratio r i) z x y o| ≤ exp (σ*J))
    (hN : 2 ≤ N) (u : TreeJet.Entry.Bundle K J (2*TreeJet.Entry.cost 2 J) U₁ᶜ T₀)
    (hv : ∀ i, testNorm k 1 (v i) ≤ exp (E₁*W₂+σ*j))
    (hl₀ : J+n ≤ l*J) (hf : Reserve F a t C j J d m₁ E₁ E₂ W₂ e₂)
    (hr : r.val ≤ B*(J:ℝ)^d) (hμ : 0 < μ₁)
    (hv₁ : (t₁.natAbs:ℝ) ≤ E₂*W₂) (hr₁ : r.val*(B:ℝ)^n = F.period^t₁*F.period^j)
    (hm : m₁ ≤ n) (hM : M₁ = demand F B C 1)
    (hn : n ≤ J) (ha : 1 ≤ M) (hs : Restored w₁ b B₂ I₁ R₂ P₂ E₁ E₂ k M₃ s j)
    (ht : Agrees Q k U₁ H₁ e₁ O R₁)
    (he : testNorm k 1 (Y₀-Q.law (O*X₁)) ≤ e₁) :
    Middle.Integral.Capped F E₁ E₂ W₂ e₂ j k Y₀ ∧
    ∀ q ≤ k, |coeff q (PowerSeries.C ((F.period^j)^3) * Y₀) -
      ((F.period^t₁)^3)⁻¹ * recent (arm S₁ B (remove Q O) n)
        (spread B₂ R₂ P₂ s t₁ x y) m₁ q| ≤ w₁ s^M₃ := by
  have hv' : 3*Real.log F.period+1 ≤ M₁ := by rw [hM]; exact demand_high F B C 1
  obtain ⟨ho,he₀,he₁⟩ := initial_pair (O := O) (Y₀ := Y₀) (v := v) (M₁ := M₁) c
    hy hu hb hN u hv hl₀ hf hr hμ hv₁ hr₁ hm hv' ht he
  have h₀ : 1 ≤ B := Nat.cast_pos.mp (F.ratio.property.trans_eq h.plan.ratio)
  have h₁ : request C 1 B ≤ M₁ := by rw [hM]; exact demand_limb F B C 1
  have hz := original_arm (O := O) (O₀ := R₁) c ho hf h₀ hn hl₀ h₁ hm ht
  have hpos : r.val*F.ratio.val^n = F.period^t₁*F.period^j := by rw [h.plan.ratio,hr₁]
  have hc (i : ℕ) (hi : i < n) (z : κ) (q : ℕ) (hq : q ≤ k) :
      |coeff q ((S₁).column B r.val X₁ i z) -
        Lag.Axis.observable b I₁ s j (Layout.level F.ratio r i) z x y q| ≤ exp (-1*(j:ℝ)) := by
    rw [System.column,System.row,h.system_terminal Q c.f₁ c.g₁ hi.le]
    refine (c.price y hy i hi.le z q hq).trans ?_
    rw [Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
    exact mul_le_mul ha (Nat.cast_le.mpr hf.original) (Nat.cast_nonneg _) (zero_le_one.trans ha)
  refine ⟨Middle.Integral.cap hf.price hμ a.decay hm hv₁ he₀ he₁,?_⟩
  exact hs x hx y hy S₁ B r (remove Q R₁) (remove Q O) X₁ Y₀ n m₁ t₁ hμ.le a.decay
    hm hv₁ hpos hf.price hc he₀ he₁ (le_refl 1) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented
end
