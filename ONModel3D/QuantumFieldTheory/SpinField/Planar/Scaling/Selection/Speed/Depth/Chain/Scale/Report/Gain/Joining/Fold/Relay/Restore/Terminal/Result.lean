module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Actual

/-! Common output for the real template expansion and the two measured terminal layers. All constants precede the templates, centers, scale interval, and true lattice depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

set_option maxHeartbeats 2000000

open Critical MeasureTheory NonGaussian Filter Finset
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Reference Recovery.Letter
open Network
open Network.Eliminate (sampleMesh)
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point radius)
open Recovery.Layer.Band.Tree (combine one)
open Recovery.Letter.Restart.Symmetry (Group3)
open TreeJet (Kernel Model Measured)
open Layout (Readout level wall mark point)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {hν : IsFreeBoundaryState betaChi ν}
    {A κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ψ : RealTest} {e : Tag.Gain} {ξ δ ε D β ζ η C : ℝ}
    {m N j B n i L : ℕ} {p : Site} {R ρ r : Spacing}
    {K : Channel (width m) (A × Tag.Bits)} {F : Flow.Frame κ} {b : Book κ}
    {P : Sensor (A × Tag.Bits) 0 L} {P' : Sensor (A × Tag.Bits) 0 (combine m L)}
    {Q : Model (↥(Layout.domain m j) → A × Tag.Bits)}
    {u₁ u₀ : Letters (A × Tag.Bits)}
    {γ : Group3 →* Equiv.Perm (A × Tag.Bits)}
    {a : Tariff hν ψ e ξ δ ρ}
    {h : Layout.Context K N j B n p R ρ F b ε r} {hi : i ≤ n}
local notation "v" => Layout.level (Flow.Frame.ratio F) r i
local notation "M" => wall L B R r i
local notation "T" => sampleMesh R M
local notation "lab" => fun c (z : A × Tag.Bits) => ζ * Tag.mark c z

theorem available (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ e ξ δ)
    (ρ : Spacing) :
    ∃ D ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∃ β > (0:ℝ), ∃ L₀ ≥ 1,
    ∀ η > (0:ℝ), ∀ b : Book κ, ∀ m n₀ : ℕ, ∀ᶠ j : ℕ in atTop,
    ∀ {N B n i L k : ℕ} {p : Site} {R r : Spacing} {ε s₀ : ℝ}
      {F : Flow.Frame κ} {K : Channel (width m) (A × Tag.Bits)},
    ∀ h : Layout.Context K N j B n p R ρ F b ε r, ∀ hi : i ≤ n, ∀ hp : ‖p‖ ≤ width m,
    (B:ℝ)^n ≤ R.val*width L → L₀ ≤ L →
    ∀ {P : Sensor (A × Tag.Bits) 0 L} {P' : Sensor (A × Tag.Bits) 0 (combine m L)}
      {γ : Group3 →* Equiv.Perm (A × Tag.Bits)} {u₁ u₀ : Letters (A × Tag.Bits)},
    P' = (one P m (Meet.Terminal.rule h.interior)).output →
    Exchange.Reads ν ψ e ξ δ γ P u₁ → Exchange.Reads ν ψ e ξ δ γ P' u₀ →
    TreeJet.Thick.Twin ν s₀ k n₀ j → k ≤ N → Passive h.interior P j s₀ →
    ∃ g : Readout (A × Tag.Bits) ℝ m N j ρ, Resolved hν h hi P g D η ∧
      ∀ {Q : Model (↥(Layout.domain m j) → A × Tag.Bits)}, Measured P ν Q →
      ∀ ζ > (0:ℝ), ReadsBoth h hi hp P Q (fun c z => ζ * Tag.mark c z) u₁ u₀ g C
        (C * (Layout.level F.ratio r i).val^(-β)) := by
  obtain ⟨a⟩ := tariff hν hf ρ
  obtain ⟨α,H,_,_,hg,_⟩ := hf
  obtain ⟨D,hD,hu⟩ := TreeJet.Elevation.uniform hν ⟨α,H,hg⟩ ρ
  refine ⟨D,hD,a.total D,a.cap.trans (a.cover hD),a.β,a.pos,a.L₀,a.minimum,?_⟩
  intro η hη b m n₀
  filter_upwards [separate b,eventually_ge_atTop n₀,precision hD hη,a.late m b.unit]
    with j hs hn he ha N B n i L k p R r ε s₀ F K h hi hp hL hl P P' γ u₁ u₀ hq hP hP' ht hk hw
  have hr : Ready hν h.interior P N j ρ D η :=
    ⟨hD,(h.plan.zone i hi).unit_le,hP.repeated,hu,s₀,k,n₀,hw,ht,hk,hn,he⟩
  refine ⟨_,resolve h hi hL hr hs,?_⟩
  intro Q hQ ζ hζ x hx hm i
  obtain ⟨h₁,h₂⟩ := actual h hi hp hL hs hr hl ha hq hP hP' hQ hζ hx hm i
  exact ⟨h₁.enlarge (a.cover hD) le_rfl, h₂.enlarge (a.cover hD) le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
