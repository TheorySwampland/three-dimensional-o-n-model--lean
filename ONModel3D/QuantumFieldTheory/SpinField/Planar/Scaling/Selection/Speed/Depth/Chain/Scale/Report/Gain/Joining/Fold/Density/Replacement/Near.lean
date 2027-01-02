module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cut the translated charge in the presence of an uncut product of exterior legs and one extra mark. All terms use the original normalized magnetic readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Replacement

open Critical Filter Finset Real MeasureTheory NonGaussian Stress TreeJet WordJet PowerSeries
open Reference Asymptotics
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Relay.Truncate (cut)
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
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m G B k s j r : ℕ} {ψ : RealTest} {e : Tag.Gain} {freq τ ζ α : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {β : Group3 →* Equiv.Perm A}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {l : Filter ℕ} {N : ℕ → ℕ}
    {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {P w : ℕ → ℝ} {R ρ : Spacing}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {d : ℕ → X}
    {U : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {C₀ C₁ C₂ b₁ L b₂ c H ξ μ : ℝ} {M : ℕ → F.Tone → ℝ}
local notation "Y" => fun j => shell m G (thickness 4 j)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x

variable (hc : Meet.Mixing.Interior K) (hf : Magnet.Correct ν ψ e freq τ)
    (hζ : 0 < ζ) (hr : Adjust.Geometry F b m G 1 B R ρ α)
    (hs : Exchange.Sensors ν ψ e freq τ hc (bits β) q l N)
    (hG : Growth ν ξ H)
    (hdata : Exchange.Inputs l N K (bits β) q U)
    (hex : Contact.Expenses K (fun k => shell m G (thickness 4 k))
      (fun i (y : A × Tag.Bits) => ζ * Tag.mark i y) q U l F b P N α C₁)
    (hend : Contact.Endpoints K (fun k => shell m G (thickness 4 k))
      (fun i (y : A × Tag.Bits) => ζ * Tag.mark i y) q l F b P N M α C₁ b₁ L b₂)

include hc hf hζ hr hs hG hdata hex hend


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
theorem near :
    ∃ C₀ ≥ (1:ℝ), ∀ k : ℕ, ∀ σ > (0:ℝ), ∀ C : ℕ, ∀ H D : ℝ,
      ∃ r ≥ 2, ∃ d₀ : ℕ, ∀ᶠ s in l, ∀ t, F.size t ≤ P s →
        ∀ j ∈ Icc (Meet.Weight.start C₀ (F.size t)) (N s), d₀ ≤ j →
        ∀ x, ‖x‖ ≤ 1 → ∀ u, Magnetic.Word.Geometry.Ready α t j u →
          let p := Contact.marks b t j u
          let S := Relay.Layout.domain m (C*j)
          let Q := TreeJet.table (hdata.baseline s (-(j:ℤ))) S x
          let T := Survey.panel K ((Y) j) mark p
          let g₀ := Profile.test U s (-(j:ℤ)) (S := T.sites)
          Expense.Record K G j p → Homogeneous (q s (-(j:ℤ))) →
          ∀ h : Survey.sites K ((Y) j) p ⊆ S, ∀ E : Finset (Survey.Index p),
          ∀ {z : Site} (hv : StatisticalMechanics.move z (box (j^2)) ⊆ S)
            (V : (↥(box (j^2)) → A × Tag.Bits) → Direction),
          Potential.Posterior.Envelope (q s (-(j:ℤ))) k (2*r) (exp (σ/2*j)) V →
          ∀ g : (↥S → A × Tag.Bits) → Direction, (∀ y, testNorm k 1 (g y) ≤ exp (H*j)) →
          let O := report (Still.channel h) (Still.values T g₀ x E)
          testNorm k 1 (Q.law (O * (g * Relay.center Q (V ∘ crop hv))) -
            Q.law (O * (g * Relay.center Q ((cut k (exp (σ*j)) ∘ V) ∘ crop hv)))) ≤
            exp (-D*j) := by
  obtain ⟨C₀,hC,J,hJ,hh⟩ := Unchanged.product hc hf hζ hr hs hG hdata.base hex hend
  refine ⟨C₀,hC,?_⟩
  intro k σ hσ C H D
  obtain ⟨d₁,ht⟩ := hh k 4 (by decide) 1 one_pos
  obtain ⟨A₀,_,d₂,hd⟩ := broad hdata.production.broad m C k
  obtain ⟨r,hr₀,hu⟩ := motion k hσ A₀ (1+J) H D
  obtain ⟨d₃,hd₃⟩ := eventually_atTop.1 hu
  refine ⟨r,hr₀,max d₁ (max d₂ d₃),?_⟩
  filter_upwards [ht,hd] with s h₁ h₂ t hsize j hj hj' x hx u hready
    p S Q T g₀ hrecord hhom h E z hv V hV g hg
  have he := hdata.base s (-(j:ℤ))
  have hb := hdata.baseline s (-(j:ℤ))
  have hp := h₂ j (mem_Icc.mpr ⟨by omega,(mem_Icc.mp hj).2⟩) hb x hx
  have hF := h₁ t hsize j hj (by omega) x hx u hready E (subset_univ _)
  have ho := observed (k := k) h hb he x mark E hJ (retained_count hrecord E) hF
  exact hd₃ j (by omega) Q (positive hb he) hhom (TreeJet.Adjust.probability hb x he S)
    hv hp _ ho V hV g hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Replacement
end
