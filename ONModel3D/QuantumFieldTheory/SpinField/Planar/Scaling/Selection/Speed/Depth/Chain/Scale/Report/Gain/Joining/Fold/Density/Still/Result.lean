module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Accept
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Unchanged.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Inputs

/-! Choose the base of the clipping threshold uniformly, before both desired precision and derivative order. The same true law supplies the full joint price and all subset moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still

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
local notation "p₀" => Profile.sample (fun i => Survey.panel K ((Y) i) mark) U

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

set_option maxHeartbeats 3000000 in
theorem result :
    ∃ C ≥ (1:ℝ), ∃ J ≥ (1:ℝ), ∀ k D : ℕ, ∀ ε > (0:ℝ), ∀ μ : ℝ,
      ∃ d : ℕ, ∀ᶠ s in l, ∀ t, F.size t ≤ P s →
        ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), d ≤ j →
        ∀ x, ‖x‖ ≤ 1 → ∀ u, Magnetic.Word.Geometry.Ready α t j u →
          Restored K ((Y) j) mark (Contact.marks b t j u) (hdata.baseline s (-(j:ℤ)))
            x k D J ε μ := by
  obtain ⟨C,hC,J,hJ,hh⟩ := Unchanged.product hc hf hζ hr hs hG hdata.base hex hend
  refine ⟨C,hC,J,hJ,?_⟩
  intro k D ε hε μ
  obtain ⟨d,hd⟩ := hh k (2+Crop.extra (μ+1) ε 2) (by omega) (ε/2) (half_pos hε)
  obtain ⟨d',hd'⟩ := hdata.production.sparse k 2 D 1 one_pos
  refine ⟨max d d',?_⟩
  filter_upwards [hd,hd'] with s h₀ h₁ t ht j hj hm x hx u hu
  have hu' := h₀ t ht j hj ((le_max_left d d').trans hm) x hx u hu
  refine restored _ (hdata.base s (-(j:ℤ))) x mark hJ hε μ D hu' ?_
  have hp := h₁ j (mem_Icc.mpr ⟨(le_max_right d d').trans hm,(mem_Icc.mp hj).2⟩) x hx
  simpa only [one_mul] using hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still
end
