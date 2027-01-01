module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Allowance

/-! Choose the continuation radius after the amplification, before the physical prices. -/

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

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096


open Shield.Frontier.Letter
open Physical.Stationary (amount)
open Real (exp)

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem reserve_series (P : Seed.Single.Pair ν m s.length η χ c) (d k : ℕ)
    {B : ℝ} (hb : 0 ≤ B) :
    ∃ y ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ r₀ ∈ Set.Ioo (0:ℝ) R,
      y*r₀ ≤ 1 ∧ Initial.Margin d (Physical.Stationary.amount P.menu + k) B (Initial.goal c P.menu.error) y r₀ ∧
      exp r₀ ≤ 3/2 := by
  obtain ⟨y,hy,R,hR,h⟩ := Physical.Stationary.allowance (s := s) P.menu d k hb
  have hy' := zero_lt_one.trans_le hy
  refine ⟨y,hy,min R y⁻¹,lt_min hR (inv_pos.mpr hy'),fun r₀ hr => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hr.2
  exact ⟨(mul_le_mul_of_nonneg_left h₂.le hy'.le).trans_eq (mul_inv_cancel₀ hy'.ne'),
    h r₀ ⟨hr.1.le,h₁⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
