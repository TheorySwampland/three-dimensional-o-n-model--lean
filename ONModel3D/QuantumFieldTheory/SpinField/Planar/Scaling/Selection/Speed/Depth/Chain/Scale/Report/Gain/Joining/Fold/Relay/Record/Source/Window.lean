module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Source.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Source.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Inputs

/-! Intersect the actual sensor visits with both annular estimates
and both error budgets. The selected sensors may depend on the
visit, but are shared by all directions and by all stopping arms. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record.Source

open Critical Filter NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (late)
open Relay.Clock (Fund Budget)
open Relay.Epoch.Physical (Sample)
open Relay.Layout (Context)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {ψ : RealTest} {g : Tag.Gain} {ξ τ₀ ζ α C₁ A₀ C b₀ d : ℝ}
    {m B : ℕ} {l : Filter ℕ} {T : ℕ → ℕ} {Λ : FieldLaw 2}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {γ : Group3 →* Equiv.Perm (A × Tag.Bits)}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)}

local notation "lab" => fun i (u : A × Tag.Bits) => ζ * Tag.mark i u

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem window (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ g ξ τ₀)
    (hζ : 0 < ζ) (hm : 1 < width m) (hc : Meet.Mixing.Interior K) (ha : Growth ν α C₁)
    (hu : Exchange.Inputs l T K γ q U) (hmark : Expense.Marked γ lab)
    (b : Book κ) [FiniteDimensional ℝ (low Λ b.base d)]
    (e : OrthonormalBasis κ ℝ (low Λ b.base d)) (R : Spacing)
    (hA : 0 ≤ A₀) (hC : 0 ≤ C) (hB : 1 < B) (hb : 3 < b₀) (k : ℕ) (ρ : Spacing)
    (hs : ∀ n₀ L₀ : ℕ, ∀ᶠ z : ℕ × ℕ in late l T,
      ∃ L, ∃ V : Sensor (A × Tag.Bits) 0 L, ∃ W : Sensor (A × Tag.Bits) 0 (combine m L),
        Sample (U := U) hν b e R B A₀ C b₀ n₀ L₀ ψ g ξ τ₀ hc γ q
          (TreeJet.Transfer.ring hν).choose (TreeJet.Thick.aperture hν).choose hu.baseline z V W) :
    ∃ D₀ ≥ (1:ℝ), ∃ a : Fund ν b D₀ A₀ C b₀ B, ∃ Z ≥ (1:ℝ), ∃ G ≥ (1:ℝ),
    ∃ β > (0:ℝ), ∃ τ > (0:ℝ), ∃ H ≥ (1:ℝ), ∃ L₀ ≥ 1, Z ≤ D₀ ∧ G ≤ D₀ ∧
    ∃ N ≥ 1, ∃ n₀ : ℕ,
    ∀ D ≥ TreeJet.Layout.budget m N, ∀ l₀ : ℕ, ∀ σ > (0:ℝ),
    ∀ (t : Budget a.u k l₀ 2 σ) (A₂ : ℝ), ∀ᶠ z : ℕ × ℕ in late l T,
      ∃ L, ∃ V : Sensor (A × Tag.Bits) 0 L, ∃ W : Sensor (A × Tag.Bits) 0 (combine m L),
      Sample (U := U) hν b e R B A₀ C b₀ n₀ L₀ ψ g ξ τ₀ hc γ q
        (TreeJet.Transfer.ring hν).choose (TreeJet.Thick.aperture hν).choose hu.baseline z V W ∧
      Relay.Relative.Resolution ν z.2 N n₀ (TreeJet.Transfer.ring hν).choose ∧
      ∀ x : X, ‖x‖ ≤ 1 →
        Epoch.Evidence K a.u D z.2 k σ t.c A₂
          (TreeJet.table (U := U) (hu.baseline z.1 (-(z.2:ℤ))) (Layout.domain m z.2) x) ∧
        ∀ {n : ℕ} {p : Site} {r : Spacing} {F : Flow.Frame κ} {δ : ℝ}
          (h : Context K N z.2 B n p R ρ F b δ r) (hp : ‖p‖ ≤ width m),
        (z.2:ℝ)^(4*N+8) ≤ r.val → (Layout.level F.ratio r n).val ≤ (width m:ℝ)^z.2 →
        Available a hν h hp V (TreeJet.table (U := U) (hu.baseline z.1 (-(z.2:ℤ)))
          (Layout.domain m z.2) x) lab U z.1 x k 0 Z G β σ H A₂ τ := by
  obtain ⟨D₀,hD₀,a,Z,hZ,G,hG,β,hβ,τ,hτ,H,hH,L₀,hL₀,h₁,h₂,hw⟩ :=
    available (U := U) (q := q) hν hf hζ hm hc ha hu.production hu.internal hu.respects
      hmark hu.baseline hu.consistent hu.base hu.forward hu.shifted b e R hA hC hB hb k ρ
  obtain ⟨N,hN,n₀,u,hun,hf'⟩ := fixed hν a hu.production hu.baseline k
  refine ⟨D₀,hD₀,a,Z,hZ,G,hG,β,hβ,τ,hτ,H,hH,L₀,hL₀,h₁,h₂,N,hN,n₀,?_⟩
  intro D hd l₀ σ hσ t A₂
  filter_upwards [hs n₀ L₀,hf' D hd l₀ σ hσ t A₂,hw N n₀ σ hσ A₂] with z hz hh hr
  obtain ⟨L,V,W,ht⟩ := hz
  refine ⟨L,V,W,ht,hh.1,fun x hx => ⟨hh.2.2 x hx,?_⟩⟩
  exact hr ht hh.2.1 hun x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record.Source
