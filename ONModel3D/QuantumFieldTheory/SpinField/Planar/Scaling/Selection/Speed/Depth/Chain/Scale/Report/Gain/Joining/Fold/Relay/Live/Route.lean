module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Live.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Live.Certificate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Physical.Route

/-! Obtain the constant and measured certificates from one selection of the actual rows and the same clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Live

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
open Relay.Record (Row)
open Relay.Epoch (Evidence)
open Relay.Epoch.Physical (Sample scope)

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

theorem route
    (u : Sample (U := U) hν b e R B A₀ C b₀ n₀ L₀ ψ g₀ ξ τ hc β₀ q θ η hbase z V W)
    (h : Context K N z.2 B n p R ρ F b ε r) (hp : ‖p‖ ≤ width m) (x : X)
    (hC : 0 ≤ C) (hZ : 1 ≤ Z) (hD : Z ≤ D₀)
    (ha : OnTime a t G Z G z.2) (hres : Resolution ν z.2 N n₀ θ)
    (hd : TreeJet.Layout.budget m N ≤ D)
    (he : Evidence K a.u D z.2 k σ t.c A₂
      (table (U := U) (hbase z.1 (-(z.2:ℤ))) (Layout.domain m z.2) x))
    (hv : Chosen (half a) hν h hp V (table (U := U) (hbase z.1 (-(z.2:ℤ)))
      (Layout.domain m z.2) x) lab U z.1 x k P Z G β σ H A₂ τ₀
      (q z.1 (-(z.2:ℤ))) (q z.1 (-(z.2:ℤ)+1)))
    (hG : 0 ≤ G) (hg : G ≤ D₀) (hβ : 0 < β)
    (hallow : G * ((z.2:ℝ)^d)^(-β) ≤ a.η/2)
    (hB : 1 < B) (hr : (z.2:ℝ)^d ≤ r.val) (hn : (B:ℝ)^n*r.val ≤ (width m:ℝ)^z.2) :
    let d₀ := t.fee (Arm.test σ k z.2) z.2 ha.1
    let T := table (U := U) (hbase z.1 (-(z.2:ℤ))) (Layout.domain m z.2) x
    ∃ g : ℕ → Readout (A × Tag.Bits) ℝ m N z.2 ρ,
    ∃ f₁ : ℕ → Readout (A × Tag.Bits) Direction m N z.2 ρ,
    ∃ g₁ : ℕ → Readout (A × Tag.Bits) ℝ m N z.2 ρ,
      Certificate d₀ hν h V T (fun i => Compare.lift (g i)) g e D n₀ θ A₀ C b₀ a.δ ∧
      Certificate d₀ hν h V T f₁ g₁ e D n₀ θ A₀ C b₀ a.δ ∧
      (∀ i, ∀ hi : i ≤ n, ∃ y : Row (half a) hν h hi hp V T lab U z.1 x k P Z G β σ H A₂ τ₀ (g i),
        y.fine = f₁ i ∧ y.child = g₁ i ∧ Restore.Terminal.Exact h hi hp T lab
          (q z.1 (-(z.2:ℤ))) (q z.1 (-(z.2:ℤ)+1)) y.child y.parent) ∧
      (B:ℝ)^n ≤ R.val*width L ∧
      (∀ i ≤ n, (B:ℝ)^i*r.val ≤ (width m:ℝ)^z.2) ∧
      ∀ i ≤ n, (z.2:ℝ)^d ≤ (Layout.level F.ratio r i).val := by
  obtain ⟨hr₀,hL,hv₀,hl⟩ := scope h ha.1 hB hr hn u.cover
  obtain ⟨g,f₁,g₁,hy⟩ := hv.table
  have c := Clock.build (a := half a) (t := t) (h := h) (e := e) (g := g) hC hZ hD ha.1 ha
    (u.measured x) u.repeated u.first hres (u.height r hr₀ 0 (hv₀ 0 (Nat.zero_le _))).1 hd
    he.first he.second he.inner (fun i hi => (u.height r hr₀ i (hv₀ i hi.le)).2)
    (fun i hi => (hy i hi).choose.resolved)
  refine ⟨g,f₁,g₁,c,?_,hy,hL,hv₀,hl⟩
  apply certificate (a := a) (t := t) (hj := ha.1) (hp := hp) (lab := lab) (E := U)
    (s := z.1) (x := x) (P := P) (H := H) (A₂ := A₂) (τ := τ₀)
      c _ hZ hD hG hg hL hβ hallow hl
  intro i hi
  obtain ⟨y,hy₁,hy₂,_⟩ := hy i hi
  exact ⟨y,hy₁,hy₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Live
end
