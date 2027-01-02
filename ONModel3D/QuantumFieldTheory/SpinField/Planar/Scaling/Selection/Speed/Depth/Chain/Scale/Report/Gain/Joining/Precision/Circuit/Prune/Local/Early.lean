module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Local.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fixed.Early
import Mathlib.Tactic.Linarith

/-! Choose the local and the preliminary prices with the same physical instruments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open MeasureTheory Filter Reference StatisticalMechanics NonGaussian Carrier
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open History (Stage Disclosure)
open Passage.Cover (Canonical)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m N L : ℕ} {κ η χ c fee C : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Balance.Book (Word A m) U} {s : List (Stage (Word A m × U))}
    {t : Balance.Track A r J b G} {P : Seed.Single.Pair ν m s.length η χ c}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}

open Critical
open Equator.Rigid (normalizedLaw)
open Translation (Tilt Weights)
open Translation.Placement (Outer Decoder Index)
open Reading (Panel groupedReader)
open Meet.Restart (Tight)
open Spectrum (Base)
open Shield.Frontier.Letter
open Real (exp)
open Selection.Letter.Packet.Field.Radial (System)
open Physical.Stationary.Measured (UpperSeries LowerSeries)
open Physical.TreeLaw (Marginals)
open Depth.Radial.Magnetic.Word.Restore

variable {v : LatticeFamily} {F : RealTest} {Q : FieldLaw 2} {Δ : ℝ}

open Shield.Cascade.Placement (Payable)
open Shield.Raw.Gate (one_alarm low_rate)
open Translation.Placement (install tests bundle)
open Recovery.Smooth.Exterior.Ball (values)
open Spherical.Atlas (Resolution)

variable {T₁ H θ C₁ γ : ℝ} {k : ℕ}
    (f : Funding hν t s P hc L κ C fee)

set_option maxHeartbeats 1600000 in
theorem Funding.localEarlyAt (hS : IsRawField v) (hf : F ≠ 0) (hq : Q ∈ clusterLaws ν v F)
    (sy : System Q Δ) (k : ℕ) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ T₁ ≥ (4:ℝ), ∃ η₁ > (0:ℝ), ∃ ρ > (0:ℝ), T₁^2*ρ < 1 ∧
      ∃ C₁ ≥ (1:ℝ), ∃ γ > (0:ℝ), f.LocalCombined v F Q Δ k T₁ η₁ ρ C₁ γ ∧
        ∃ η₂ > (0:ℝ), f.FiniteWords v F Q Δ k T₁ η₂ ρ C₁ γ α := by
  have hp₀ := Product.strength_large hα hα'
  obtain ⟨T₀,hT₀,hp⟩ := Shield.Cascade.Placement.product sy hν hS hf hq
    P.menu.positive P.menu.leakage.1 P.menu.leakage.2 ((show (0:ℝ) < 24 by norm_num).trans_le hp₀) one_pos
  have ht : 0 < T₀ := (by norm_num : (0:ℝ) < 100).trans_le hT₀
  obtain ⟨θ₀,hθ₀,_,hθ₂⟩ := one_alarm hT₀
  let θ := min θ₀ (T₀^(-Product.strength α))
  have hθ : 0 < θ := lt_min hθ₀ (Real.rpow_pos_of_pos ht _)
  have hθ' := (mul_le_mul_of_nonneg_left (show θ ≤ θ₀ from min_le_left _ _)
    (show (0:ℝ) ≤ 3 by norm_num)).trans hθ₂
  obtain ⟨H,sc,hsc⟩ := Product.scheme_for P.menu hT₀ hθ hp₀ (min_le_right _ _)
  obtain ⟨C₁,hC₁,γ,hγ,pay⟩ := hp T₀ le_rfl H sc.wide θ hθ hθ' k
  have pay₀ : Payable hν Q Δ m k χ 24 H T₀ θ C₁ γ :=
    Shield.Cascade.Placement.Payable.weaken (hν := hν) pay ((by norm_num : (1:ℝ) ≤ 100).trans hT₀) hp₀
  have hu := low_rate hT₀
  exact ⟨T₀,(by norm_num : (4:ℝ) ≤ 100).trans hT₀,f.mass H T₀,f.mass_pos H ht,
    T₀*(2*(T₀^4)⁻¹),mul_pos ht (mul_pos zero_lt_two hu.1),hu.2.2.2,
    C₁,hC₁,γ,hγ,f.localCombined hS hf hq sy sc pay₀,
    f.testFloor H T₀ α,f.testFloor_pos H α ht,
    f.first_words hS hf hq sy hα hα' sc hsc pay⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
