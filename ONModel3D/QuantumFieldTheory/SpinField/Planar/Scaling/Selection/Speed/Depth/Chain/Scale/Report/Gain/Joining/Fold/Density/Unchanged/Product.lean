module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Unchanged.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Residue.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window.Collection
import Mathlib.Tactic.Positivity

/-! Every subset of untouched legs has the prescribed moment on the genuine joint record. The base raised to the number of legs is fixed before the order and exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Unchanged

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
    (he : ∀ s n S, Profile.base ∘ Profile.test U s n (S := S) = Meet.Mixing.mean (q s n) S)
    (hex : Contact.Expenses K (fun k => shell m G (thickness 4 k))
      (fun i (y : A × Tag.Bits) => ζ * Tag.mark i y) q U l F b P N α C₁)
    (hend : Contact.Endpoints K (fun k => shell m G (thickness 4 k))
      (fun i (y : A × Tag.Bits) => ζ * Tag.mark i y) q l F b P N M α C₁ b₁ L b₂)

include hc hf hζ hr hs hG he hex hend

set_option maxHeartbeats 1800000 in
theorem prices :
    ∃ C ≥ (1:ℝ), C₁ ≤ C ∧ Whitney.Mark.History K G F b α C ∧
      ∃ J ≥ (1:ℝ), Priced K G mark q U l F b P N α C J := by
  have hm := Nat.one_lt_cast.mp (F.period_gt.trans_eq hr.width_eq)
  obtain ⟨C,hC,hrec⟩ := Exchange.Window.records hc hr
  let D := max C C₁
  have hist : Whitney.Mark.History K G F b α D :=
    fun t j hj => hrec t j ((Layer.later (F.size_nonneg t) (le_max_left ..)).trans hj)
  obtain ⟨J,hJ,hj⟩ := Residue.uniform hG hc hf hm hr.index hζ hs
  exact ⟨D,hC.trans (le_max_left ..),le_max_right ..,hist,J+1,
    hJ.trans (le_add_of_nonneg_right zero_le_one),priced hist he hex hend (le_max_right ..) hj⟩

set_option maxHeartbeats 1800000 in
theorem product :
    ∃ C ≥ (1:ℝ), ∃ J ≥ (1:ℝ), ∀ k : ℕ, ∀ r ≥ 1, ∀ ε > (0:ℝ),
    ∃ d : ℕ, ∀ᶠ s in l, ∀ t, F.size t ≤ P s →
      ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), d ≤ j →
      ∀ x, ‖x‖ ≤ 1 → ∀ u, Magnetic.Word.Geometry.Ready α t j u →
        let T := Survey.panel K ((Y) j) mark (Contact.marks b t j u)
        let p := Meet.Mixing.mean (q s (-(j:ℤ))) T.sites
        ∀ S ⊆ T.legs, ∑ o ∈ T.atoms, p (T.joint o) *
          testNorm k 1 (∏ i ∈ S, T.leg (Profile.test U s (-(j:ℤ))) o i x)^r ≤
            (exp (ε*j)*J^S.card)^r := by
  obtain ⟨C,hC,_,_,J,hJ,hp⟩ := prices hc hf hζ hr hs hG he hex hend
  refine ⟨C,hC,J,hJ,fun k r hr ε hε => ?_⟩
  obtain ⟨d,hd⟩ := hp k r hr ε hε
  refine ⟨d,?_⟩
  filter_upwards [hd] with s hs t ht j hj hj' x hx u hu T p S hS
  obtain ⟨hv,hb⟩ := hs t ht j hj hj' x hx u hu
  exact Covered.moment T _ p x hb hv (pow_nonneg (zero_le_one.trans hJ) _) (fun o _ _ h =>
    Bounded.product T _ x h S hS)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Unchanged
end
