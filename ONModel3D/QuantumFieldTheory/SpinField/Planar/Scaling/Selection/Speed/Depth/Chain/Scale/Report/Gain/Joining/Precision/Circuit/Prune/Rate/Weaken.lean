module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Trial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Reuse the higher-order menu for the original trial without changing the width or the margins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement

open Critical Finset Filter MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Experiment (Pixels)
open Experiment.Reading (regroup groupedReader)
open Frontier.Letter
open Frontier.Letter.Physical
open Physical.Stationary.Measured (request UpperSeries)
open Physical.TreeLaw (charts areas samples privateRows chartPrice Rules)
open Real (exp log)
open Equator.Rigid (normalizedLaw)
open Translation (Tilt)
open Translation.Placement (Outer Decoder Index finer install bundle tests)
open Recovery.Smooth.Exterior.Ball (values)
open Depth.Radial.Magnetic.Word.Restore.Product (Position Spot Chart Wide)
open Depth.Radial.Magnetic.Word.Restore.Product.Chart (spacing label sizeAt)
open Letter.Packet.Field
open scoped Classical Topology

attribute [local instance 2000] indexDecidable stopDecidable

variable {m extra : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Q : FieldLaw 2} {Δ χ ε P₁ H θ t C : ℝ}
    {R₀ : LatticeFamily} {F : RealTest}

local notation "l₀" => (atTop.curry atTop : Filter (ℕ × ℕ))


theorem Payable.weaken {hν : IsFreeBoundaryState betaChi ν} {γ : ℝ} (h : Payable hν Q Δ m extra χ P₁ H t θ C γ)
    (ht : 1 ≤ t) (hp : 24 ≤ P₁) : Payable hν Q Δ m extra χ 24 H t θ C γ := by
  intro B U _ _ _ _ _ _ _ _ ρ J b G b₀ W T S τ δ D₀ hT hd
    outer₀ decoder K₀ d₀ κ B₀ r₀ y hw hs ha hb hc hk hm ho hcost he hu p σ hx
    I _ u d n c hwide i₀
  refine (h b₀ hT hd hw hs ha hb hc hk hm ho hcost he hu p σ hx c hwide i₀).mono ?_
  intro e he'
  dsimp only
  intro S₀ f hf hrare
  refine (he' S₀ f hf hrare).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  exact pow_le_pow_left₀ (Real.rpow_nonneg (zero_le_one.trans ht) _)
    (Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg hp)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end
