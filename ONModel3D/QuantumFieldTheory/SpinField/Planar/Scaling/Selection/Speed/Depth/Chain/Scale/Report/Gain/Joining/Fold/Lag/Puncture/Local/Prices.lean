module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Rate

/-! Combine the measured endpoint prices and uncut magnetic units on a single late window, independently of derivative order and tolerance. -/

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

set_option maxHeartbeats 2400000 in
theorem prices :
    ∃ C ≥ (1:ℝ), ∃ E ≥ (1:ℝ), Rates l N P F b K G mark₀ q U α C E := by
  obtain ⟨C,hC,hC',hist,J,hJ,hjoint⟩ :=
    Density.Unchanged.prices hc hf hζ hr hs hG hdata.base hex hend
  obtain ⟨A₀,hA₀,hprice⟩ := unit_prices hG hμ hsrc hdata.consistent hdata.base hex hC' hist
  exact ⟨C,hC,max A₀ (1+J),hA₀.trans (le_max_left ..),
    rates hist hJ hjoint hprice (le_max_left ..) (le_max_right ..)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
