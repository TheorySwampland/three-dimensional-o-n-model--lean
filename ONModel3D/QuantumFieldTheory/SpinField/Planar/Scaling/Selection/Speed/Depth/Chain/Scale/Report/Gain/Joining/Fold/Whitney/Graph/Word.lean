module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Graph.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window.Collection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Inputs
import Mathlib.Tactic.Linarith

/-! The same observed sensor and the same ordinary expansion pay the comparison. No uniform scalar bound on the inverse of an individual observed mass is imposed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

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
    {m G B k s j : ℕ} {ψ : RealTest} {e : Tag.Gain} {freq τ ζ α : ℝ}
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

set_option maxHeartbeats 2400000 in
theorem measured_graphs (hν : IsFreeBoundaryState betaChi ν)
    (hc : Meet.Mixing.Interior K) (hf : Magnet.Correct ν ψ e freq τ) (hζ : 0 < ζ)
    (hr : Adjust.Geometry F b m G 1 B R ρ α)
    (hs : Exchange.Sensors ν ψ e freq τ hc (bits β) q l N)
    (hG : Growth ν ξ H)
    (hw : PositiveScale l w) (ht : Tendsto (· + 1) l l) (hd : d =O[l] w)
    (h₀ : Meet.Weight.Room l w P N) (h₁ : Meet.Weight.Room l w (P ∘ (· + 1)) (N ∘ (· + 1)))
    (hdata : Exchange.Inputs l N K (bits β) q U)
    (hsparse : Sparse l w d K U)
    (hμ : 0 ≤ μ) (hsrc : Contact.Sources ν K G mark (bits β) q l F b P N α C₁ μ)
    (hex : Contact.Expenses K Y mark q U l F b P N α C₁)
    (hend : Contact.Endpoints K Y mark q l F b P N M α C₁ b₁ L b₂)
    (hB : 1 ≤ b₁)
    (ho : Contact.Ordinary l F b P N p₀ M α C₁ C₂ b₂) :
    Graphs l w d F (Short.read b.unit b.base b.left b.right p₀) := by
  obtain ⟨A₀,hA,c,hc₀,D₀,_,hov⟩ := Exchange.Window.overflow hν hc hf hζ hr hs P
  obtain ⟨D₁,hD,hrec⟩ := Exchange.Window.records hc hr
  let D := max D₁ (max C₁ D₀)
  have hD' : 1 ≤ D := hD.trans (le_max_left ..)
  have hist : Mark.History K G F b α D :=
    fun t j hj => hrec t j ((Layer.later (F.size_nonneg t) (le_max_left ..)).trans hj)
  have hC : C₁ ≤ D := (le_max_left ..).trans (le_max_right ..)
  have hₐ : D₀ ≤ D := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨A₁,hA₁,Z,hZ,hv⟩ := Mark.visits hist hG hμ hsrc hdata.consistent hdata.base
    hdata.production hex hend hov hC hₐ hB hc₀ hA
  have hh := Leaf.charge_pos hc₀
  have hm := Mark.both hw hd ht h₀ h₁ hdata.baseline hsparse hist hD' hv hh hA₁ hZ hA
    (by linarith only [hB])
  have ht₀ : 2 ≤ F.protect := (by norm_num : (2:ℝ) ≤ 32).trans hr.protect
  exact Gate.assemble hw ht h₀ h₁ ht₀ (hr.large.trans_eq hr.ratio.symm) hr.margin ho
    (Profile.sample_graded _ _) (half_pos hh) (Mark.costBase_one (by linarith only [hA]) _) hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
