module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Oriented.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Oriented.Protection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Oriented.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Rung

/-! Use a single enlarged physical box to obtain both directions of the original axial comparison. -/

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
    {m N j B L L₀ Lmin n₀ D C l k s T : ℕ} {R ρ r : Spacing}
    {Λ : FieldLaw 2} {w : ℝ} {b : Book κ} [FiniteDimensional ℝ (low Λ b.base w)]
    {θ η A₀ C₀ b₀ ε G Z D₀ σ β H A₂ M ξ τ₀ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {p : Site} {a : Fund ν b D₀ A₀ C₀ b₀ B} {t : Budget a.u k 2 2 σ}
    {e : OrthonormalBasis κ ℝ (low Λ b.base w)}

variable {t₂ : F.Tone} {w₂ : Contact.Words t₂} {g B₃ d₁ m₂ dref : ℕ} {v₀ : ℤ} {σ₁ : ℝ}
    (u : Segment F d₁ j (C*j) m₂ v₀)
local notation "p₁" => Contact.marks b t₂ j w₂
local notation "W₁" => Survey.shell m g (Survey.thickness 4 j)
variable {i₁ : Survey.Index (Contact.marks b t₂ j w₂)} {v₁ : Site}
local notation "z₀" => Prod.fst (List.get p₁ i₁)
local notation "d₀" => Prod.fst (Prod.snd (List.get p₁ i₁))
local notation "p₂" => (z₀+v₁)

variable {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {h : Context K N (C*j) B u.n (((Contact.marks b t₂ j w₂).get i₁).1+v₁) R ρ F b ε u.entrance}
    {α : Sensor A 0 L}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction}
    {hbase : Baseline U s (-(j:ℤ))}
    {lab : Fin 2 → A → ℝ} {x y : X} {hl : j^2 ≤ (C*j)^2} {hj : 1 ≤ C*j}

open Trace.Dilate (Certified)
open TreeJet (report)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)

local notation "Q₁" => TreeJet.table (U := U) (s := s) (n := -(j:ℤ)) hbase (Layout.domain m (C*j)) x
variable {I : Type} [Fintype I] {T₀ : TreeJet.Kernel (↥(Layout.domain m (C*j)) → A) I}
    {v : I → Direction} {Y₀ : Direction} {E₁ W δ E₂ H₀ M₀ : ℝ} {d m₁ M₁ : ℕ} {t₁ : ℤ}
    (c : Certified a t hν h α e (TreeJet.table (U := U) (s := s) (n := -(j:ℤ)) hbase (Layout.domain m (C*j)) x)
      lab U V s j hl x C D n₀ θ Z G β H A₂ M hj)

local notation "S₁" => h.system Q₁ c.f₁ c.g₁
local notation "M₄" => demand F B C 1
local notation "T₁" => Survey.panel K W₁ lab p₁
local notation "Yplus" => Lag.Puncture.reference T₁ U s j (V s j) x y v₁ i₁
local notation "Yminus" => Lag.Puncture.reference T₁ U s j (V s j) x y (Survey.axis d₀+v₁) i₁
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
local notation "minDist" => max (((d₀:ℕ):ℝ)*exp (-σ₁*W₂)) (F.period^v₀*F.period^j)


theorem comparison (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hu : Trace.Dilate.Schedule a t m N (C*j) G Z β H A₂ M)
    (hF : F.period = (width m:ℝ)) (hN : 2 ≤ N) (hC : 2 ≤ C) (hM : 1 ≤ M)
    (hs : Restored w₁ b B₂ I₁ R₂ P₂ E₁ E₂ k M₃ s j)
    (hc : Columns F b I₁ d₁ s j (C*j) k σ)
    (hf : Reserve F a t C j (C*j) d₁ m₂ E₁ E₂ W₂ e₂) (hμ : 0 < μ₁)
    (hv : (v₀.natAbs:ℝ) ≤ E₂*W₂)
    (he : Exterior K lab hbase F b ε B₃ C k (M₄+1) σ₁ W₂ E₁ σ (heightPrice a C 2))
    (hr : Lag.Puncture.Axial.Positions (j := j) (s := s) (U := U) K hbase lab (V s j) x y
      dref (Layout.size m (C*j)) k (σ*C) e₁)
    (ht : F.size t₂ ≤ B₃*W₂) (hw : Magnetic.Word.Geometry.Ready ε t₂ j w₂)
    (hrec : Expense.Record K g j p₁) (hd : dref ≤ j) (hbox : ‖p₂‖ ≤ F.period^(C*j))
    (h₀ : minDist ≤ ‖v₁‖) (h₁ : minDist ≤ ‖v₁-Survey.axis d₀‖)
    (h₂ : minDist ≤ ‖Survey.axis d₀+v₁‖) :
    ∃ (ha : z₀ ∈ Layout.domain m (C*j))
      (hp : z₀ + Survey.axis d₀ ∈ Layout.domain m (C*j))
      (hn : z₀ - Survey.axis d₀ ∈ Layout.domain m (C*j)),
    (Middle.Integral.Capped F E₁ E₂ W₂ e₂ j k Yplus ∧
    ∀ q ≤ k, |coeff q (PowerSeries.C ((F.period^j)^3) * Yplus) -
      ((F.period^v₀)^3)⁻¹ * recent (arm S₁ B (remove Q₁
        (product lab U s j x (List.get p₁ i₁) (z₀+Survey.axis d₀) ha hp)) u.n)
        (spread B₂ R₂ P₂ s v₀ x y) m₂ q| ≤ w₁ s^M₃) ∧
    Middle.Integral.Capped F E₁ E₂ W₂ e₂ j k Yminus ∧
    ∀ q ≤ k, |coeff q (PowerSeries.C ((F.period^j)^3) * Yminus) -
      ((F.period^v₀)^3)⁻¹ * recent (arm S₁ B (remove Q₁
        (product lab U s j x (List.get p₁ i₁) (z₀-Survey.axis d₀) ha hn)) u.n)
        (spread B₂ R₂ P₂ s v₀ x y) m₂ q| ≤ w₁ s^M₃ := by
  obtain ⟨hS,hr₀⟩ := record_room hrec hC hF hd
  obtain ⟨hd₀,harea⟩ := hr₀ i₁
  have ha : z₀ ∈ Layout.domain m (C*j) :=
    hS (Survey.included K W₁ p₁ i₁ (by simp [Survey.support]))
  have harea₁ := harea v₁ hbox
  have hp := Lag.Puncture.Axial.Room.plus harea₁
  have hn := Lag.Puncture.Axial.Room.minus harea₁
  have hax := hr W₁ p₁ i₁ hd₀ v₁ hS harea₁
  obtain ⟨hplus,hminus⟩ := protect (i := i₁) (v := v₁) u h ht hx hw he ha hp hn h₀ h₁ h₂
  have hh : u.entrance.val*(B:ℝ)^u.n = F.period^v₀*F.period^j := by
    rw [← h.plan.ratio,u.label]
  refine ⟨ha,hp,hn,?_⟩
  exact dual (i₁ := i₁) (v₁ := v₁) (hS := hS) (ha := ha) (hpos := hp) (hneg := hn)
    (hI := (Lag.Puncture.Axial.Room.target harea₁).2) (hbase := hbase)
    c hx hy hu (u.columns hc hf.period.1 hf.original hx hy) hN hplus hminus hax hf
    (u.upper h.plan.ratio) hμ hv hh u.keep u.cut.length hM hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented
end
