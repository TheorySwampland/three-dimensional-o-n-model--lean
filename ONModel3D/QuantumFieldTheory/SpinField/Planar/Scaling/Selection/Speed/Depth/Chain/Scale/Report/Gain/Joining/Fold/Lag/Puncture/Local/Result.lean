module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Prices
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Removed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Sharp

/-! The shifted strips, measured magnetic moments and charged cutoff all apply at one common lower threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Critical Filter Finset Real MeasureTheory NonGaussian Stress TreeJet WordJet PowerSeries
open Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Network
open Network.Flow.Mark (Book)
open Meet (PositiveScale)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth)
open Survey (Index thickness shell)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m G B k s j r : ℕ} {ψ : RealTest} {e : Tag.Gain} {freq τ ζ α : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {β : Group3 →* Equiv.Perm A}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {l : Filter ℕ} {N : ℕ → ℕ}
    {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {P w : ℕ → ℝ} {R ρ : Spacing}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {C₀ C₁ C₂ b₁ L b₂ c H ξ μ : ℝ} {M : ℕ → F.Tone → ℝ}
local notation "Y₀" => fun j => shell m G (thickness 4 j)
local notation "mark₀" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x

variable (hc : Meet.Mixing.Interior K) (hf : Magnet.Correct ν ψ e freq τ)
    (hζ : 0 < ζ) (hr : Adjust.Geometry F b m G 1 B R ρ α)
    (hs : Exchange.Sensors ν ψ e freq τ hc (bits β) q l N)
    (hG : Growth ν ξ H)
    (hdata : Exchange.Inputs l N K (bits β) q U)
    (hμ : 0 ≤ μ) (hsrc : Contact.Sources ν K G
      (fun i (x : A × Tag.Bits) => ζ * Tag.mark i x) (bits β) q l F b P N α C₁ μ)
    (hex : Contact.Expenses K (fun j => shell m G (thickness 4 j))
      (fun i (x : A × Tag.Bits) => ζ * Tag.mark i x) q U l F b P N α C₁)
    (hend : Contact.Endpoints K (fun j => shell m G (thickness 4 j))
      (fun i (x : A × Tag.Bits) => ζ * Tag.mark i x) q l F b P N M α C₁ b₁ L b₂)

include hc hf hζ hr hs hG hdata hμ hsrc hex hend

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3800000 in
theorem available (hstrip : Strip.Estimates l N K U) :
    (∃ C ≥ (1:ℝ), Plain l N U K Y₀ mark₀ F b P α C) ∧
     ∃ C ≥ (1:ℝ), Matching l U K G mark₀ F b α hdata.baseline N P q C := by
  obtain ⟨C,hC,H₁,hH₁,hp⟩ := prices hc hf hζ hr hs hG hdata hμ hsrc hex hend
  have hb := hdata.production.broad
  refine ⟨⟨C,hC,hp.plain hH₁ hstrip hb hdata.baseline hdata.consistent hdata.base⟩,?_⟩
  obtain ⟨C',_,ht⟩ := Density.Replacement.near hc hf hζ hr hs hG hdata hex hend
  refine ⟨max C C',hC.trans (le_max_left ..),?_⟩
  intro k R D σ hσ
  obtain ⟨r,hr',d₁,h₁⟩ := ht k σ hσ R H₁ ((D:ℝ)+1)
  let B₀ := Density.Replacement.budget m R
  have hB : TreeJet.Layout.budget m 1 ≤ B₀ := le_max_left ..
  obtain ⟨d₂,h₂⟩ := hp.ready hstrip hb B₀ 1 k D σ
  refine ⟨max r 72,by omega,max 4 (max d₁ d₂),?_⟩
  filter_upwards [h₁,h₂] with s h₁ h₂ t hsize j hj hj' x y hx _ u hu p S Y hh h c hv V hV
  obtain ⟨hl,hu'⟩ := mem_Icc.mp hj
  have hleft := (Layer.later (F.size_nonneg t) (le_max_left C C')).trans hl
  have hright := (Layer.later (F.size_nonneg t) (le_max_right C C')).trans hl
  obtain ⟨hm,hq⟩ := h₂ t hsize j (mem_Icc.mpr ⟨hleft,hu'⟩) (by omega) x hx u hu
  have ha := hdata.baseline s (-(j:ℤ))
  have he := hdata.base s (-(j:ℤ))
  have hco : Consistent U s (-(j:ℤ)) := hdata.consistent s _
  have hS : S ⊆ box (Probe.size B₀ j) := Density.Replacement.domain m R j
  obtain ⟨E,hE,hQ⟩ := hq ha S hS
  have hz := Condition.center_of_envelope hE.one hQ.budget
    (Density.Replacement.positive ha he) hh (TreeJet.Adjust.probability ha x he S)
    hv (hV.mono le_rfl (by omega) le_rfl) hE.envelope
  refine ⟨outside ha hco he h mark₀ x y hv V hm hQ hB hS hE hz,?_⟩
  intro i hi
  have hu₀ := uncut ha hco he h mark₀ x y hv V hm hQ hB hS hE hz (by omega) i hi
  have hc₀ := h₁ t hsize j (mem_Icc.mpr ⟨hright,hu'⟩) (by omega) x hx u hu
    hm.1 hh h (univ.erase i) hv (V x y) (hV.mono le_rfl (by omega) le_rfl)
    (signal h mark₀ U s j x i) (fun _ => hm.2.1 i _)
  unfold Matched
  dsimp only
  erw [omitted (K := K) (Y := Y) mark₀ i]
  exact ⟨hu₀.1,Density.Replacement.join (D := D) (by omega) hu₀.2 hc₀⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
