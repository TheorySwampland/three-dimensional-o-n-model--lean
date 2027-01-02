module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fixed.Early
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Shell.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Buffer.Panel

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the alarm and the mesh after fixing the decay power and the small coefficient. -/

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
theorem Funding.bufferedAt (hS : IsRawField v) (hf : F ≠ 0) (hq : Q ∈ clusterLaws ν v F)
    (sy : System Q Δ) (k : ℕ) (d : ℝ) (hd : 0 ≤ d) (hT : 100 ≤ T₁)
    (hallow : Precision.Circuit.Prune.Nest.Admitted (normalizedLaw Q) T₁
      (Physical.Stationary.Measured.request (Product.strength (1/(32*d+256))) χ))
    {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ η₂ > (0:ℝ), ∃ ρ > (0:ℝ), ρ ≤ T₁^(-(128*d+1024)) ∧
      ∃ C₁ ≥ (1:ℝ), ∃ γ > (0:ℝ), f.BufferWords v F Q Δ k T₁ η₂ ρ C₁ γ α := by
  have hν₁ : 0 < 1/(32*d+256) := by positivity
  have hν₂ : 1/(32*d+256) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hd])
  have hp₀ := Product.strength_large hν₁ hν₂
  have ht : 0 < T₁ := (by norm_num : (0:ℝ) < 100).trans_le hT
  let θ := min (exp (-T₁)/3) (T₁^(-(Product.strength (1/(32*d+256))/α)))
  have hθ : 0 < θ := lt_min (div_pos (Real.exp_pos _) (by norm_num)) (Real.rpow_pos_of_pos ht _)
  have hθ' : 3*θ ≤ exp (-T₁) := by
    linarith only [show θ ≤ exp (-T₁)/3 from min_le_left _ _]
  obtain ⟨H,sc,hsc⟩ := Product.scheme_budget P.menu hT hθ hp₀ hα hα' (min_le_right _ _)
  obtain ⟨C₁,hC₁,γ,hγ,pay⟩ := Shield.Cascade.Placement.buffer_payable hν sy
    P.menu.leakage.1 P.menu.leakage.2 hθ ((by norm_num : (0:ℝ) < 24).trans_le hp₀)
    hallow hθ' hT P.menu.positive sc.wide hα hα' k
  have hu := Product.reserve_spec hT hν₁
  refine ⟨f.testFloor H T₁ (1/(32*d+256)),f.testFloor_pos H _ ht,
    T₁*(2*Product.reserve T₁ (1/(32*d+256))),mul_pos ht (mul_pos zero_lt_two hu.1),?_,
    C₁,hC₁,γ,hγ,f.buffer_words hS hf hq sy hν₁ sc hsc pay⟩
  have ht₂ : 2 ≤ T₁ := by linarith only [hT]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht₂ hu.1.le) ht.le).trans_eq ?_
  unfold Product.reserve
  calc
    _ = T₁^(1:ℝ) * (T₁^(1:ℝ)*T₁^(-(4/(1/(32*d+256))+2:ℝ))) := by rw [Real.rpow_one]
    _ = _ := by
      rw [← Real.rpow_add ht,← Real.rpow_add ht,one_div,div_inv_eq_mul]
      congr 1
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
