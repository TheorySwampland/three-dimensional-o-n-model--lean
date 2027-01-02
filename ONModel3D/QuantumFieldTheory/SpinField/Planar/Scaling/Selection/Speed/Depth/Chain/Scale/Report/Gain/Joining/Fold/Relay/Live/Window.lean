module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Live.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Live.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Source.Window

/-! Read every stop with one original budget and half its tolerance, retaining the exact child and parent and the remaining error allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Live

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
set_option maxHeartbeats 1800000 in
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
    ∀ (t : Budget a.u k l₀ 2 σ) (A₂ : ℝ) (P : ℕ), ∀ᶠ z : ℕ × ℕ in late l T,
      ∃ L, ∃ V : Sensor (A × Tag.Bits) 0 L, ∃ W : Sensor (A × Tag.Bits) 0 (combine m L),
      Sample (U := U) hν b e R B A₀ C b₀ n₀ L₀ ψ g ξ τ₀ hc γ q
        (TreeJet.Transfer.ring hν).choose (TreeJet.Thick.aperture hν).choose hu.baseline z V W ∧
      Relay.Relative.Resolution ν z.2 N n₀ (TreeJet.Transfer.ring hν).choose ∧
      G * ((z.2:ℝ)^(4*N+8))^(-β) ≤ a.η/2 ∧
      ∀ x : X, ‖x‖ ≤ 1 →
        Epoch.Evidence K a.u D z.2 k σ t.c A₂
          (TreeJet.table (U := U) (hu.baseline z.1 (-(z.2:ℤ))) (Layout.domain m z.2) x) ∧
        ∀ {n : ℕ} {p : Site} {r : Spacing} {F : Flow.Frame κ} {δ : ℝ}
          (h : Context K N z.2 B n p R ρ F b δ r) (hp : ‖p‖ ≤ width m),
        (z.2:ℝ)^(4*N+8) ≤ r.val → (Layout.level F.ratio r n).val ≤ (width m:ℝ)^z.2 →
        Chosen (half a) hν h hp V (TreeJet.table (U := U) (hu.baseline z.1 (-(z.2:ℤ)))
          (Layout.domain m z.2) x) lab U z.1 x k P Z G β σ H A₂ τ
          (q z.1 (-(z.2:ℤ))) (q z.1 (-(z.2:ℤ)+1)) := by
  obtain ⟨Z,hZ,G,hG,β,hβ,τ,hτ,H,hH,L₀,hL₀,hread⟩ :=
    Relay.Positive.joint (κ := κ) (q := q) (U := U)
      hν hf hζ hm hc ha hu.production hu.internal hu.respects hmark hu.baseline hu.consistent
      hu.base hu.forward hu.shifted k ρ
  have hD₀ : 1 ≤ max Z G := hZ.trans (le_max_left ..)
  obtain ⟨a⟩ := Clock.fund hν b hD₀ hA hC hB hb
  obtain ⟨N,hN,n₀,u,hun,hf'⟩ := Record.Source.fixed hν a hu.production hu.baseline k
  refine ⟨_,hD₀,a,Z,hZ,G,hG,β,hβ,τ,hτ,H,hH,L₀,hL₀,le_max_left ..,le_max_right ..,N,hN,n₀,?_⟩
  intro D hd l₀ σ hσ t A₂ P
  have hc₀ := Layout.precision_pos a.u
  have hc₁ := (Layout.precision_le a.u).trans a.u.tuning.narrow.2
  have hl := allowance a G hβ (by omega : 1 ≤ 4*N+8)
  filter_upwards [hs n₀ L₀,hf' D hd l₀ σ hσ t A₂,TreeJet.late_high.eventually hl,
    hread b N (half a).η (half a).small n₀ (max Z G) (le_max_left ..) (le_max_right ..)
      σ hσ _ hc₀ hc₁ A₂ P] with z hz hh he hr
  obtain ⟨L,V,W,y⟩ := hz
  refine ⟨L,V,W,y,hh.1,he,fun x hx => ⟨hh.2.2 x hx,?_⟩⟩
  intro n p r F δ h hp hlow hhigh i hi
  have hr₀ : 1 ≤ r.val := (show (1:ℝ) ≤ 128 by norm_num).trans h.plan.start.large_radius
  have hu' : (B:ℝ)^n*r.val ≤ (width m:ℝ)^z.2 := by
    simpa only [Layout.level,h.plan.ratio] using hhigh
  have hL := (Epoch.initial hB.le hr₀ hu' y.cover).1
  obtain ⟨g,g₁,g₀,f₁,f₀,hg,hex,h₁,h₀,hf⟩ := hr L y.large y.parent y.fine y.coarse
    hh.2.1 hun y.second x hx h hp hL hlow hhigh i hi
  exact ⟨g,⟨g₁,g₀,f₁,f₀,hg,h₁,h₀,hf⟩,hex⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Live
end
