module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.SideAt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Spacing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Gap

/-! Control the axial response at a fixed small probe, then cover every allowed probe
and every retained depth on the same physical realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Critical Filter Finset MeasureTheory NonGaussian Selection.Reference WordJet Network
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
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n L L₀ Lmin n₀ D C l k s T : ℕ} {R ρ r : Spacing}
    {Λ : FieldLaw 2} {w : ℝ} {b : Book κ} [FiniteDimensional ℝ (low Λ b.base w)]
    {θ η A₀ C₀ b₀ ε G Z D₀ σ β H A₂ M ξ τ₀ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {a : Fund ν b D₀ A₀ C₀ b₀ B} {t : Budget a.u k 2 2 σ}
    {e : OrthonormalBasis κ ℝ (low Λ b.base w)}

variable {K : Channel (width m) (A × Tag.Bits)}
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {ψ : RealTest} {g₀ : Tag.Gain} {hc : Meet.Mixing.Interior K}
    {γ : Group3 →* Equiv.Perm (A × Tag.Bits)} {q : ℕ → ℤ → Letters (A × Tag.Bits)}
    {lab : Fin 2 → A × Tag.Bits → ℝ}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word (A × Tag.Bits) (j^2) → Direction}
    {hbase : ∀ i t, Baseline U i t} {z : ℕ × ℕ}
    {α : Sensor (A × Tag.Bits) 0 L} {W : Sensor (A × Tag.Bits) 0 (combine m L)}

open Trace.Dilate (Ready Certified)
variable {d₁ m₂ : ℕ} {x y : X}
    (z₀ : Ready (U := U) a t hν e R ρ ψ g₀ ξ τ₀ hc γ q θ η hbase lab V
      (s,j) C (C*j) T N D n₀ L₀ Lmin Z G β H A₂ M)
local notation "hb₁" => hbase s (-(j:ℤ))
local notation "Q₁" => TreeJet.table (U := U) (s := s) (n := -(j:ℤ)) hb₁ (Layout.domain m (C*j)) x

variable {E₁ E₂ σ₁ : ℝ} {g : ℕ}
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)

open Reconcile
open Survey (Index)

variable {t₂ : F.Tone} {w₂ : Contact.Words t₂} {B₃ : ℕ} {r₃ : QFTInfra.Foundation.Point 2} {K₃ : ℝ}
open Lag.Puncture
open Middle.Integral (exclusion offsetPrice)
open Middle.Reference (anchor pair ends)
variable {i₃ : Index (Contact.marks b t₂ j w₂)} {dref : ℕ}
local notation "v₃₀" => Tile.address (Subtype.val (Signal.step F j)) 0 r₃
local notation "points" => Contact.marks b t₂ j w₂
local notation "z₃" => Prod.fst (List.get points i₃)
local notation "d₃" => Prod.fst (Prod.snd (List.get points i₃))
local notation "i₀" => Prod.snd (Prod.snd (List.get points i₃))
local notation "y₃" => Middle.Reference.anchor t₂ j z₃
local notation "ρ₃" => Tile.scale b w₂ (Target.numbering b j w₂ i₃)
local notation "a₃" => F.tone (F.octave ρ₃)
local notation "T₃₀" => Middle.Reference.ends z₃ d₃ d₃ i₀
local notation "p₃₀" => (z₃+v₃₀)
local notation "T₁" => Survey.panel K (Survey.shell m g (Survey.thickness 4 j)) lab points
local notation "Y₁" => Lag.Puncture.reference T₁ U s j (V s j) x y v₃₀ i₃
local notation "μ₁" => ((B:ℝ)^3*a.a.r)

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


open Density.Graph
open Network.Flow (Wide)
variable {P₃ M₆ P₄ : ℕ} {v₃ : Wide} {p₃ : Family ℕ X (Table.Map F.Tone)}
    {T₄ E₄ : ℝ}

include z₀ in
theorem Integral.side_reading (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hr : Restored w₁ b B₂ I₁ R₂ P₂ E₁ E₂ k M₃ s j)
    (hc : Columns F b I₁ d₁ s j (C*j) k σ)
    (hf : ∀ m' ≥ m₂, (m':ℝ) ≤ Lag.Band.span F*j →
      Reserve F a t C j (C*j) d₁ m' E₁ E₂ W₂ e₂) (hμ : 0 < μ₁)
    (hM : 1 ≤ M) (hτ : ∃ v : ℤ, b.unit.val = F.period^v)
    (hw : Oriented.Exterior K lab hb₁ F b ε B₃ C k (M₄+1)
      (exclusion F K₃) W₂ E₁ σ (Oriented.heightPrice a C 2))
    (hpos : Lag.Puncture.Axial.Positions (j := j) (s := s) (U := U) K hb₁ lab (V s j) x y
      dref (Layout.size m (C*j)) k (σ*C) (exp (-((M₄:ℝ)+1)*j)))
    (hdref : dref ≤ j) (hK : 0 ≤ K₃)
    (hC : 2 ≤ C) (hN : 2 ≤ N) (hD : TreeJet.Layout.budget m N ≤ D)
    (hV : Density.Graph.Measure.Visit.ResultWith w₁ b K g lab U hbase ε ρ τ₁ v₃ R₂ p₃ s j k M₆ P₄ (P₃+2) C E₄ H T₄)
    (hA : T₄ ≤ A₂) (h₁ : (Q₁).law 1 = 1)
    (ht₀ : F.size t₂ ≤ E₄*W₂)
    (ht₂ : F.size t₂ ≤ B₃*W₂) (hready : Magnetic.Word.Geometry.Ready ε t₂ j w₂)
    (hF : F.period = (width m:ℝ)) (he : F.ends = b.ends)
    (hd : 4*N+8 ≤ d₁) (hm : 1 ≤ m₂)
    (hupper : (m₂:ℝ) ≤ Lag.Band.span F*j) (hW : 1 ≤ W₂)
    (hrec : Expense.Record K g j points)
    (ha : Trace.Range.Available K N (C*j) B R ρ F b ε)
    (hfit : ∀ p₀ : Site, ‖p₀‖ ≤ F.period^j * exp (offsetPrice F K₃ * W₂) →
      ‖p₀‖ ≤ F.period^(C*j))
    (hb₀ : (Signal.step F j).val * ‖v₃₀‖ ≤ exp (K₃*W₂))
    (hb : Tile.Bounds (Signal.step F j).val (exp (-K₃*W₂)) (exp (K₃*W₂)) r₃ 0 v₃₀ 0)
    (hb' : Tile.Bounds (Signal.step F j).val (exp (-K₃*W₂)) (exp (K₃*W₂))
      r₃ (Tile.axis ρ₃) v₃₀ (Survey.axis d₃))
    (hstep : ∀ v : ℤ, (v.natAbs:ℝ) ≤ E₂*W₂ → 2*(Signal.step F j).val ≤ F.period^v)
    (hcost : Integral.tickCost F K₃ ≤ E₂) :
    Integral.Capped F E₁ E₂ W₂ e₂ j k Y₁ ∧
    ∀ v : ℤ, (v.natAbs:ℝ) ≤ E₂*W₂ →
      4*F.period^v ≤ QFTInfra.Foundation.radius r₃ → 4*F.period^v ≤ QFTInfra.Foundation.radius (r₃-Tile.axis ρ₃) →
      ∀ m' ≥ m₂, (m':ℝ) ≤ Lag.Band.span F*j →
      Integral.Reads b F (y₃+r₃,F.tone v) m' k P₃
        (fun T₅ => Integral.Active w₁ b t₂ lab U τ₁ v₃ R₂ p₃ s j x k M₆ P₄ ε
          (E₄*W₂) (y₃+r₃,F.tone v) (T₅ ∪ T₃₀))
        (spread B₂ R₂ P₂ s v x y) (Middle.Reference.pair y₃ a₃ a₃ i₀)
        (PowerSeries.C ((F.period^j)^3)*Y₁) (w₁ s^M₃) := by
  have read (v : ℤ) (hv : (v.natAbs:ℝ) ≤ E₂*W₂)
      (hz : 4*F.period^v ≤ QFTInfra.Foundation.radius r₃) (hz' : 4*F.period^v ≤ QFTInfra.Foundation.radius (r₃-Tile.axis ρ₃))
      (m' : ℕ) (hm' : m₂ ≤ m') (hup : (m':ℝ) ≤ Lag.Band.span F*j) :=
    Integral.side_at (i₃ := i₃) (r₃ := r₃) (v₀ := v) (m₂ := m')
      z₀ hx hy hr hc (hf m' hm' hup) hμ hv hM hτ hw hpos hdref hK hC hN hD
      hV hA h₁ ht₀ ht₂ hready hF he hd (hm.trans hm') hW hrec ha hfit hb₀ hb hb'
      (hstep v hv) hz hz'
  have hv := (Integral.tick_bound F hK hW).trans
    (mul_le_mul_of_nonneg_right hcost (zero_le_one.trans hW))
  obtain ⟨hz,hz'⟩ := Integral.side_tick hW i₃ hb hb'
  exact ⟨(read _ hv hz hz' m₂ le_rfl hupper).1,
    fun v hv ha hb m' hm' hup => (read v hv ha hb m' hm' hup).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
