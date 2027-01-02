module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Refinement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Threshold
import Mathlib.Tactic.Linarith

/-! Build the ordinary estimates for the actual magnetic profile. The two endpoints and the uniform expense may start at independent thresholds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Critical Filter Finset Real MeasureTheory NonGaussian Stress TreeJet WordJet PowerSeries
open Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Network
open Network.Flow.Mark (Book)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open Meet.Mixing (mean)
open Meet.Weight (start)
open Survey (Index thickness shell)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m G B k s j : ℕ} {ψ : RealTest} {e : Tag.Gain} {freq τ ζ α : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {β : Group3 →* Equiv.Perm A}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {l : Filter ℕ} {N : ℕ → ℕ}
    {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {P : ℕ → ℝ} {R ρ : Spacing}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {C₀ C₁ C₂ b₁ L b₂ c H : ℝ} {M : ℕ → F.Tone → ℝ}
local notation "Y" => fun j => shell m G (thickness 4 j)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x
local notation "p₀" => Profile.sample (fun i => Survey.panel K ((Y) i) mark) U

open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
variable [Nonempty A]

set_option maxHeartbeats 2400000 in
theorem ordinary (hν : IsFreeBoundaryState betaChi ν) (hc : Meet.Mixing.Interior K)
    (hf : Magnet.Correct ν ψ e freq τ) (hζ : 0 < ζ)
    (hr : Adjust.Geometry F b m G 1 B R ρ α)
    (hs : Sensors ν ψ e freq τ hc (bits β) q l N)
    (hK : Respects (bits β) K)
    (hb : ∀ s n, Baseline U s n) (hcons : ∀ s n, Consistent U s n)
    (he : ∀ s n S, Profile.base ∘ Profile.test U s n (S := S) = mean (q s n) S)
    (hp : Production l N K U) (hi : Expense.Internal l N (bits β) U)
    (hfw : Exchange.Forward l N K U) (hsh : Exchange.Shifted l N U)
    (hex : Contact.Expenses K Y mark q U l F b P N α C₁)
    (hend : Contact.Endpoints K Y mark q l F b P N M α C₂ b₁ L b₂)
    (h₁ : 1 ≤ b₁) (hL : 0 ≤ L) (hb₂ : 0 < b₂) :
    Contact.Ordinary l F b P N p₀ M α (max 1 (max C₁ C₂)) (Survey.allowance b₁ L) b₂ := by
  let D := max 1 (max C₁ C₂)
  have hd : 1 ≤ D := le_max_left ..
  have he' := hend.later (show C₂ ≤ D from (le_max_right ..).trans (le_max_right ..))
  have hv : Contact.Expenses K Y mark q U l F b P N α D := by
    intro k η hη
    obtain ⟨d,hd',hq⟩ := hex k η hη
    refine ⟨d,hd',?_⟩
    filter_upwards [hq] with s hs' t ht j hj
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    have h₀ : C₁ ≤ D := (le_max_left ..).trans (le_max_right ..)
    exact hs' t ht j (mem_Icc.mpr ⟨(Layer.later (F.size_nonneg t) h₀).trans hl,hu⟩)
  refine ⟨hd,by linarith only [Survey.enough h₁ hL,h₁],hb₂,?_,hv.control he' h₁ hL he,
    refinement hν hc hf hζ hr hs hK hb hcons he hp hi hfw hsh hex hend h₁⟩
  filter_upwards [he'] with s hs' t ht
  obtain ⟨v,hv',hu⟩ := hs' t ht
  exact ⟨v,hv',fun j hj x _ => (hu j hj).initial h₁ hL hb₂ he x⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
