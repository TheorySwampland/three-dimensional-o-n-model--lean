module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Era.Dilated.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Marker.Chosen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Physical.Route

/-! Build the constant and measured certificates from a single sensor at arbitrary center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate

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
    [MeasurableSingletonClass A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N J j B n L L₀ Lmin n₀ D C l k s T : ℕ} {R ρ r : Spacing}
    {Λ : FieldLaw 2} {w : ℝ} {b : Book κ} [FiniteDimensional ℝ (low Λ b.base w)]
    {θ η A₀ C₀ b₀ ε G Z D₀ σ β H A₂ M ξ τ₀ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {p : Site} {a : Fund ν b D₀ A₀ C₀ b₀ B} {t : Budget a.u k l 2 σ}
    {e : OrthonormalBasis κ ℝ (low Λ b.base w)}

variable {K : Channel (width m) (A × Tag.Bits)}
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {ψ : RealTest} {g₀ : Tag.Gain} {hc : Meet.Mixing.Interior K}
    {γ : Group3 →* Equiv.Perm (A × Tag.Bits)} {q : ℕ → ℤ → Letters (A × Tag.Bits)}
    {lab : Fin 2 → A × Tag.Bits → ℝ}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word (A × Tag.Bits) (j^2) → Direction}
    {hbase : ∀ i t, Baseline U i t} {z : ℕ × ℕ}
    {α : Sensor (A × Tag.Bits) 0 L} {W : Sensor (A × Tag.Bits) 0 (combine m L)}
    {x : X}

local notation "Q₀" => table (U := U) (hbase (Prod.fst z) (-((Prod.snd z:ℕ):ℤ)))
  (Layout.domain m J) x

theorem route
    (hs : Lag.Endcap.Domain.Sample (U := U) hν b e R B A₀ C₀ b₀ n₀ L₀
      ψ g₀ ξ τ₀ hc γ q θ η hbase z T α W)
    (ht : Schedule a t m N J G Z β H A₂ M)
    (hres : Relative.Resolution ν J N n₀ θ) (hD : TreeJet.Layout.budget m N ≤ D)
    (hT : J ≤ T)
    (h : Context K N J B n p R ρ F b ε r)
    (hC₀ : 0 ≤ C₀) (hZ : 1 ≤ Z) (hz : Z ≤ D₀) (hG : 0 ≤ G) (hg : G ≤ D₀)
    (hβ : 0 < β) (hB : 1 < B)
    (hr : (J:ℝ)^(4*N+8) ≤ r.val) (hn : (B:ℝ)^n*r.val ≤ (width m:ℝ)^J)
    (he : Epoch.Evidence K a.u D J k σ t.c A₂ Q₀)
    (hm : (B:ℝ)^n ≤ R.val*width L →
      Marker.Chosen (Live.half a) hν h α Q₀ lab (U ∘ layer C) z.1 x k Z G β σ H A₂) :
    let d₀ := t.fee (Arm.test σ k J) J ht.timely.1
    ∃ g : ℕ → Readout (A × Tag.Bits) ℝ m N J ρ,
    ∃ f₁ : ℕ → Readout (A × Tag.Bits) Direction m N J ρ,
    ∃ g₁ : ℕ → Readout (A × Tag.Bits) ℝ m N J ρ,
      Certificate d₀ hν h α Q₀ (fun i => Compare.lift (g i)) g e D n₀ θ A₀ C₀ b₀ a.δ ∧
      Certificate d₀ hν h α Q₀ f₁ g₁ e D n₀ θ A₀ C₀ b₀ a.δ ∧
      (∀ i, ∀ hi : i ≤ n, ∃ u : Marker.Row (Live.half a) hν h hi α Q₀
          lab (U ∘ layer C) z.1 x k Z G β σ H A₂ (g i),
        u.fine = f₁ i ∧ u.child = g₁ i) ∧
      (B:ℝ)^n ≤ R.val*width L ∧
      (∀ i ≤ n, (B:ℝ)^i*r.val ≤ (width m:ℝ)^J) ∧
      ∀ i ≤ n, (J:ℝ)^(4*N+8) ≤ (Layout.level F.ratio r i).val := by
  have hwidth : (width m:ℝ)^J ≤ (width m:ℝ)^T :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr
      (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)) hT
  obtain ⟨hr₀,hL,hvol,hlo⟩ := Epoch.Physical.scope h ht.timely.1 hB hr hn (hwidth.trans hs.cover)
  obtain ⟨g,f₁,g₁,hrow⟩ := (hm hL).table
  have hp : Restore.Passive hc α J θ := fun n hn => hs.first n (hn.trans hT)
  have hheight := fun i (hi : i ≤ n) => hs.height r hr₀ i ((hvol i hi).trans hwidth)
  have c := Clock.build (a := Live.half a) (t := t) (h := h) (e := e) (g := g)
    hC₀ hZ hz ht.timely.1 ht.timely (hs.measured (Layout.domain m J) x) hs.ordinary.repeated
    hp hres (hheight 0 (Nat.zero_le _)).1 hD he.first he.second he.inner
    (fun i hi => (hheight i hi.le).2) (fun i hi => (hrow i hi).choose.resolved)
  have c₁ := Era.Middle.certificate (a := a) (t := t) (hj := ht.timely.1)
    c hrow hZ hz hG hg hL hβ ht.allowance hlo
  exact ⟨g,f₁,g₁,c,c₁,hrow,hL,hvol,hlo⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate
end
