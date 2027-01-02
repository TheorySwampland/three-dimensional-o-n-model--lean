module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Residue.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Unchanged.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Depth
import Mathlib.Tactic.Positivity

/-! Uniform propagation for the real magnetic sensor. A single cylinder accuracy controls all ready words without choosing a different cutoff for any leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue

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
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {d : ℕ → X}
    {U : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {C₀ C₁ C₂ b₁ L b₂ c H ξ μ : ℝ} {M : ℕ → F.Tone → ℝ}
local notation "Y" => fun j => shell m G (thickness 4 j)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x
local notation "p₀" => Profile.sample (fun i => Survey.panel K ((Y) i) mark) U

open Meet.Taylor (table)
open Meet.Mixing (mean)

def Propagates {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (K : Channel (width m) A) (g : ℕ) (mark₀ : Fin 2 → A → ℝ)
    (q : ℕ → ℤ → Letters A) (U : ℤ → Expansion ℕ A X) (l : Filter ℕ)
    (F : Flow.Frame κ) (b : Book κ) (P : ℕ → ℝ) (N : ℕ → ℕ) (α C : ℝ) :=
  ∀ k M : ℕ, ∃ n : ℕ, ∀ r ≥ 1, ∃ d : ℕ, ∀ᶠ s in l,
    ∀ t, F.size t ≤ P s → ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), d ≤ j →
    ∀ x : X, ‖x‖ ≤ 1 → ∀ u, Magnetic.Word.Geometry.Ready α t j u →
      let T := Survey.panel K (Entry.thin m g j) mark₀ (Contact.marks b t j u)
      ∀ hq : ∀ S y, 0 < entries (q s (-(j:ℤ))) S y,
      ∀ h : T.Test →ₗ[ℝ] Direction, Estimate (table (q s (-(j:ℤ))) hq T.sites) k r
        (exp (-(n:ℝ)*j)) h →
        testNorm k 1 (pulse T (Profile.test U s (-(j:ℤ))) x h) ≤ exp (-(M:ℝ)*j)

set_option maxHeartbeats 2200000 in
theorem propagation (hc : Meet.Mixing.Interior K) (hf : Magnet.Correct ν ψ e freq τ)
    (hζ : 0 < ζ) (hr : Adjust.Geometry F b m G 1 B R ρ α)
    (hs : Exchange.Sensors ν ψ e freq τ hc (bits β) q l N)
    (hG : Growth ν ξ H)
    (he : ∀ s n S, Profile.base ∘ Profile.test U s n (S := S) = mean (q s n) S)
    (hμ : 0 ≤ μ) (hsrc : Contact.Sources ν K G mark (bits β) q l F b P N α C₁ μ)
    (hex : Contact.Expenses K Y mark q U l F b P N α C₁)
    (hend : Contact.Endpoints K Y mark q l F b P N M α C₁ b₁ L b₂) :
    ∃ C ≥ (1:ℝ), Whitney.Mark.History K G F b α C ∧
      Propagates K G mark q U l F b P N α C := by
  obtain ⟨C,hC,hC',hist,J,hJ,hpriced⟩ := Unchanged.prices hc hf hζ hr hs hG he hex hend
  obtain ⟨γ,hγ,hγ'⟩ := Expense.denominator hG hμ zero_le_one hist (hsrc.later hC')
  obtain ⟨Z,hZ,hz⟩ := Expense.marker_bound mark
  refine ⟨C,hC,hist,fun k M₀ => ?_⟩
  obtain ⟨n,hn⟩ := price hJ Z k γ M₀
  refine ⟨n,fun r hr => ?_⟩
  obtain ⟨d,hd⟩ := hpriced k r hr 1 zero_lt_one
  refine ⟨max d 1,?_⟩
  filter_upwards [hd,hγ'] with s hw hbound t ht j hj hj' x hx u hu T hq h hh
  obtain ⟨hp,hcost⟩ := hw t ht j hj ((le_max_left ..).trans hj') x hx u hu
  rw [one_mul] at hcost
  have hz₀ := record K (Entry.thin m G j) mark (Contact.marks b t j u)
    (q s (-(j:ℤ))) hq (zero_le_one.trans hZ) hz
  have hl : T.legs.card ≤ j :=
    (Survey.panel_card ..).trans_le ((Contact.marks_length u).trans_le hu.length)
  exact result hZ hz₀ hp hl hcost hJ hγ (fun i _ => hbound t ht j hj u hu i)
    (he ..) (hn j ((le_max_right ..).trans hj')) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue
end
