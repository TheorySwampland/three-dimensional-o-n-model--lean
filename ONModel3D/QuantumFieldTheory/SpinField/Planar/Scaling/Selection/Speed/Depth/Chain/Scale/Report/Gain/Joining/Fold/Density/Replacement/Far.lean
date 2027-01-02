module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Near
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restore both the centered insertion and the simultaneous product of retained observations. Their joint error has the prescribed exponential precision. -/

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


variable [Nonempty A]

set_option maxRecDepth 6144 in
set_option maxHeartbeats 3200000 in
theorem far :
    ∃ C₀ ≥ (1:ℝ), ∃ J ≥ (1:ℝ), ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ σ > (0:ℝ),
      ∀ C : ℕ, ∀ D : ℝ, ∃ r ≥ 2, ∃ d₀ : ℕ, ∀ᶠ s in l, ∀ t, F.size t ≤ P s →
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
          let O := report (Still.channel h) (Still.values T g₀ x E)
          let O' := report (Still.channel h) (Still.clipped T g₀ x E J ε k j)
          testNorm k 1 (Q.law (O * Relay.center Q (V ∘ crop hv)) -
            Q.law (O' * Relay.center Q ((cut k (exp (σ*j)) ∘ V) ∘ crop hv))) ≤
            exp (-D*j) := by
  obtain ⟨C₂,hC₂,hnear⟩ := near hc hf hζ hr hs hG hdata hex hend
  obtain ⟨C₃,_,J,hJ,hstill⟩ := Still.result hc hf hζ hr hs hG hdata hex hend
  refine ⟨max C₂ C₃,hC₂.trans (le_max_left ..),J,hJ,?_⟩
  intro k ε hε σ hσ C D
  obtain ⟨r,hr₀,d₁,h₁⟩ := hnear k σ hσ C 0 (D+1)
  obtain ⟨A₀,_,d₂,h₂⟩ := broad hdata.production.broad m C k
  obtain ⟨d₃,h₃⟩ := hstill k (budget m C) ε hε (D+1+1+A₀+σ+J)
  refine ⟨r,hr₀,max d₁ (max d₂ d₃),?_⟩
  filter_upwards [h₁,h₂,h₃] with s hn hq ht t hsize j hj hj' x hx u hready
    p S Q T g₀ hrecord hhom h E z hv V hV O O'
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  have hnear' := hn t hsize j (mem_Icc.mpr
    ⟨(Layer.later (F.size_nonneg t) (le_max_left C₂ C₃)).trans hj₁,hj₂⟩)
    (by omega) x hx u hready hrecord hhom h E hv V hV 1
      (fun _ => by rw [zero_mul,exp_zero]; exact (test_one ..).le)
  simp only [one_mul] at hnear'
  have hb := hdata.baseline s (-(j:ℤ))
  have hp := hq j (mem_Icc.mpr ⟨by omega,hj₂⟩) hb x hx
  have hh := ht t hsize j (mem_Icc.mpr
    ⟨(Layer.later (F.size_nonneg t) (le_max_right C₂ C₃)).trans hj₁,hj₂⟩)
    (by omega) x hx u hready
  have hj₀ : 1 ≤ j := by have := hrecord.large'; omega
  exact join hj₀ hnear' (exterior (D := D+1) (H := A₀) (σ := σ) hb hh hJ
    hrecord hp h E hv V)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Replacement
end
