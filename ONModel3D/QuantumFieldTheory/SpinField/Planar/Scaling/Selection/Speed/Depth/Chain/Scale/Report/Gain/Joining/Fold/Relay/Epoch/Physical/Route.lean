module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Physical.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Physical.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Table

/-! Make a single measured choice for every row and retain those very
rows alongside their certificate. The walls come from the sampled
visit, with the original budget and the same observed table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch.Physical

open Critical Filter MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Baseline table)
open Relay.Clock (Fund Budget OnTime)
open Relay.Layout (Context Readout)
open Relay.Relative (Resolution Certificate)
open Relay.Record (Available Row)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {κ A X : Type} [Fintype κ] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m L L₀ n₀ B N n d D k P l : ℕ} {w A₀ C b₀ ξ τ θ η : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {hν : IsFreeBoundaryState betaChi ν} {b : Book κ} [FiniteDimensional ℝ (low Q b.base w)]
    {e : OrthonormalBasis κ ℝ (low Q b.base w)} {R ρ r : Spacing}
    {ψ : RealTest} {g₀ : Tag.Gain} {hc : Meet.Mixing.Interior K}
    {β₀ : Group3 →* Equiv.Perm (A × Tag.Bits)} {q : ℕ → ℤ → Letters (A × Tag.Bits)}
    {hbase : ∀ i t, Baseline U i t} {z : ℕ × ℕ}
    {V : Sensor (A × Tag.Bits) 0 L} {W : Sensor (A × Tag.Bits) 0 (combine m L)}
    {p : Site} {F : Flow.Frame κ} {lab : Fin 2 → A × Tag.Bits → ℝ}
    {D₀ Z G M ε β σ H A₂ τ₀ : ℝ}
    {a : Fund ν b D₀ A₀ C b₀ B} {t : Budget a.u k l M σ}

theorem Sample.route
    (u : Sample (U := U) hν b e R B A₀ C b₀ n₀ L₀ ψ g₀ ξ τ hc β₀ q θ η hbase z V W)
    (h : Context K N z.2 B n p R ρ F b ε r) (hp : ‖p‖ ≤ width m) (x : X)
    (hC : 0 ≤ C) (hZ : 1 ≤ Z) (hD : Z ≤ D₀)
    (ha : OnTime a t G Z G z.2) (hres : Resolution ν z.2 N n₀ θ)
    (hd : TreeJet.Layout.budget m N ≤ D)
    (he : Evidence K a.u D z.2 k σ t.c A₂
      (table (U := U) (hbase z.1 (-(z.2:ℤ))) (Layout.domain m z.2) x))
    (hv : Available a hν h hp V (table (U := U) (hbase z.1 (-(z.2:ℤ)))
      (Layout.domain m z.2) x) lab U z.1 x k P Z G β σ H A₂ τ₀)
    (hB : 1 < B) (hr : (z.2:ℝ)^d ≤ r.val) (hn : (B:ℝ)^n*r.val ≤ (width m:ℝ)^z.2) :
    let d₀ := t.fee (Arm.test σ k z.2) z.2 ha.1
    let T := table (U := U) (hbase z.1 (-(z.2:ℤ))) (Layout.domain m z.2) x
    ∃ g : ℕ → Readout (A × Tag.Bits) ℝ m N z.2 ρ,
      Certificate d₀ hν h V T (fun i => Compare.lift (g i)) g e D n₀ θ A₀ C b₀ a.δ ∧
      (∀ i, ∀ hi : i ≤ n, Nonempty (Row a hν h hi hp V T lab U z.1 x k P Z G β σ H A₂ τ₀ (g i))) ∧
      (B:ℝ)^n ≤ R.val*width L ∧
      (∀ i ≤ n, (B:ℝ)^i*r.val ≤ (width m:ℝ)^z.2) ∧
      ∀ i ≤ n, (z.2:ℝ)^d ≤ (Layout.level F.ratio r i).val := by
  obtain ⟨hr₀,hL,hv₀,hl⟩ := scope h ha.1 hB hr hn u.cover
  obtain ⟨g,hg⟩ := hv.table
  refine ⟨g,?_,hg,hL,hv₀,hl⟩
  exact Clock.build (h := h) (e := e) hC hZ hD ha.1 ha (u.measured x) u.repeated
    u.first hres (u.height r hr₀ 0 (hv₀ 0 (Nat.zero_le _))).1 hd
    he.first he.second he.inner (fun i hi => (u.height r hr₀ i (hv₀ i hi.le)).2)
    (Record.resolution hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch.Physical
end
