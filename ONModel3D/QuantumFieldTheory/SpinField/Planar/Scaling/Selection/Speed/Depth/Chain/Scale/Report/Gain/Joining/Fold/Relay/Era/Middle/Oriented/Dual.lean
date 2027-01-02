module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Oriented.Single

/-! Read the two directed references on the same physical insertion, with the same offset and all original normalization factors. -/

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
set_option maxHeartbeats 650000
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

variable {p₁ : List Signal.Mark} {i₁ : Survey.Index p₁} {v₁ : Site}
    {W₁ : Signal.Mark → ℕ × Finset Site}
local notation "z₀" => Prod.fst (List.get p₁ i₁)
local notation "d₀" => Prod.fst (Prod.snd (List.get p₁ i₁))
local notation "p₂" => (z₀+v₁)

variable {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {h : Context K N J B n ((p₁.get i₁).1+v₁) R ρ F b ε r} {α : Sensor A 0 L}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction}
    {hbase : Baseline U s (-(j:ℤ))}
    {lab : Fin 2 → A → ℝ} {x y : X} {hl : j^2 ≤ J^2} {hj : 1 ≤ J}

open Trace.Dilate (Certified)
open TreeJet (report)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)

variable {ha : (p₁.get i₁).1 ∈ Layout.domain m J}
    {hpos : (p₁.get i₁).1 + Survey.axis (p₁.get i₁).2.1 ∈ Layout.domain m J}
    {hneg : (p₁.get i₁).1 - Survey.axis (p₁.get i₁).2.1 ∈ Layout.domain m J}
    {hS : Survey.sites K W₁ p₁ ⊆ Layout.domain m J}
    {hI : StatisticalMechanics.move ((p₁.get i₁).1+v₁) (box (j^2)) ⊆ Layout.domain m J}

local notation "Q₁" => TreeJet.table (U := U) (s := s) (n := -(j:ℤ)) hbase (Layout.domain m J) x
variable {I : Type} [Fintype I] {T₀ : TreeJet.Kernel (↥(Layout.domain m J) → A) I}
    {v : I → Direction} {Y₀ : Direction} {E₁ W δ E₂ H₀ M₀ : ℝ} {d m₁ M₁ : ℕ} {t₁ : ℤ}
    (c : Certified a t hν h α e (TreeJet.table (U := U) (s := s) (n := -(j:ℤ)) hbase (Layout.domain m J) x)
      lab U V s j hl x C D n₀ θ Z G β H A₂ M hj)

local notation "S₁" => h.system Q₁ c.f₁ c.g₁
local notation "Z₁" => Layout.height R (Layout.level F.ratio r n)
local notation "U₁" => (StatisticalMechanics.move p₂ (box Z₁) : Set Site)
local notation "K₁" => t.fee (Arm.test σ k J) J hj
local notation "H₁" => exp (heightPrice a C 2 * j)

local notation "M₄" => demand F B C 1
local notation "Oplus" => product lab U s j x (List.get p₁ i₁) (z₀+Survey.axis d₀) ha hpos
local notation "Ominus" => product lab U s j x (List.get p₁ i₁) (z₀-Survey.axis d₀) ha hneg
local notation "T₁" => Survey.panel K W₁ lab p₁
local notation "Yplus" => Lag.Puncture.reference T₁ U s j (V s j) x y v₁ i₁
local notation "Yminus" => Lag.Puncture.reference T₁ U s j (V s j) x y (Survey.axis d₀+v₁) i₁
local notation "V₁" => Potential.Posterior.crop hl (V s j x y)
local notation "X₁" => Record.signal h Q₁ k σ V₁
local notation "μ₁" => ((B:ℝ)^3*a.a.r)
local notation "e₁" => exp (-((M₄:ℝ)+1)*j)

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

theorem dual (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hu : Trace.Dilate.Schedule a t m N J G Z β H A₂ M)
    (hb : ∀ i ≤ n, ∀ z o, o ≤ k →
      |Lag.Axis.observable b (fun s j u => Lag.insertMarked lab U s j u (V s j)) s j
        (Layout.level F.ratio r i) z x y o| ≤ exp (σ*J))
    (hN : 2 ≤ N)
    (hplus : Lag.Puncture.Middle.Double.Pair (S := Layout.domain m J) (j := j) (s := s)
      hbase K lab x (p₁.get i₁) (z₀+Survey.axis d₀) ha hpos p₂ Z₁ k C (M₄+1)
      (exp (E₁*W₂+σ*j)) (heightPrice a C 2))
    (hminus : Lag.Puncture.Middle.Double.Pair (S := Layout.domain m J) (j := j) (s := s)
      hbase K lab x (p₁.get i₁) (z₀-Survey.axis d₀) ha hneg p₂ Z₁ k C (M₄+1)
      (exp (E₁*W₂+σ*j)) (heightPrice a C 2))
    (href : Lag.Puncture.Axial.Clipped (K := K) (Y := W₁) (p := p₁) (S := Layout.domain m J)
      (U := U) (j := j) (s := s) hbase lab (V s j) x y i₁ v₁ k (σ*C) e₁ hS hI hpos hneg)
    (hf : Reserve F a t C j J d m₁ E₁ E₂ W₂ e₂)
    (hr : r.val ≤ B*(J:ℝ)^d) (hμ : 0 < μ₁)
    (hv₁ : (t₁.natAbs:ℝ) ≤ E₂*W₂) (hr₁ : r.val*(B:ℝ)^n = F.period^t₁*F.period^j)
    (hm : m₁ ≤ n)
    (hn : n ≤ J) (hMpos : 1 ≤ M) (hs : Restored w₁ b B₂ I₁ R₂ P₂ E₁ E₂ k M₃ s j) :
    (Middle.Integral.Capped F E₁ E₂ W₂ e₂ j k Yplus ∧
    ∀ q ≤ k, |coeff q (PowerSeries.C ((F.period^j)^3) * Yplus) -
      ((F.period^t₁)^3)⁻¹ * recent (arm S₁ B (remove Q₁ Oplus) n)
        (spread B₂ R₂ P₂ s t₁ x y) m₁ q| ≤ w₁ s^M₃) ∧
    Middle.Integral.Capped F E₁ E₂ W₂ e₂ j k Yminus ∧
    ∀ q ≤ k, |coeff q (PowerSeries.C ((F.period^j)^3) * Yminus) -
      ((F.period^t₁)^3)⁻¹ * recent (arm S₁ B (remove Q₁ Ominus) n)
        (spread B₂ R₂ P₂ s t₁ x y) m₁ q| ≤ w₁ s^M₃ := by
  have hd := directed (σ := σ) (C := C) (hS := hS) (hab := hbase)
    (i := i₁) (v := v₁) (V := V) (x := x) (y := y) h hf.length ha hpos hneg hI href hl
  exact ⟨single (Y₀ := Yplus) (a₁ := p₁.get i₁) (z₁ := z₀+Survey.axis d₀)
    (ha := ha) (hz := hpos) (hbase := hbase) c hx hy hu hb hN hplus
    hf hr hμ hv₁ hr₁ hm hn hMpos hs hd.1,
    single (Y₀ := Yminus) (a₁ := p₁.get i₁) (z₁ := z₀-Survey.axis d₀)
    (ha := ha) (hz := hneg) (hbase := hbase) c hx hy hu hb hN hminus
    hf hr hμ hv₁ hr₁ hm hn hMpos hs hd.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented
end
