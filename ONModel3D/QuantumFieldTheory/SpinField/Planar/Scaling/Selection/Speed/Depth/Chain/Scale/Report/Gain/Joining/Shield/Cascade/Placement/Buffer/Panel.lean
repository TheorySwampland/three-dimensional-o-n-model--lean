module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Buffer.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Buffer.Obtain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Buffer.Placed
import Mathlib.Tactic.Linarith

/-! Use the same outer chart for all restarts and all labels, allowing the annuli to be nested. The initial margin is chosen after the volume coefficient. -/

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
open Depth.Radial.Magnetic.Word.Restore.Product (Position Spot Chart Buffered)
open Depth.Radial.Magnetic.Word.Restore.Product.Chart (spacing label sizeAt)
open Letter.Packet.Field
open scoped Classical Topology

attribute [local instance 2000] indexDecidable stopDecidable

variable {m extra : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Q : FieldLaw 2} {Δ χ α P₁ H θ t C : ℝ}
    {R₀ : LatticeFamily} {F : RealTest}

local notation "l₀" => (atTop.curry atTop : Filter (ℕ × ℕ))

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
theorem buffer_payable (hν : IsFreeBoundaryState betaChi ν)
    (sy : Radial.System Q Δ)
    (hχ : 0 < χ) (hχ' : χ ≤ 1) (hθ : 0 < θ) (hP : 0 < P₁)
    (hallow : Precision.Circuit.Prune.Nest.Admitted (normalizedLaw Q) t (request P₁ χ))
    (hθ' : 3*θ ≤ exp (-t)) (ht' : 100 ≤ t) (hm : 0 < m) (hH : 100 ≤ H)
    (hα : 0 < α) (hα' : α ≤ 1) (extra : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ γ > (0:ℝ), BufferPayable hν Q Δ m extra χ P₁ H t θ α C γ := by
  obtain ⟨K,hK,hplace⟩ := Chart.buffered_placed hm H hH
  have hK' : 1 ≤ K/α := (one_le_div hα).mpr (hα'.trans hK)
  refine ⟨K/α+extra+1,by linarith only [hK',Nat.cast_nonneg (α := ℝ) extra],
    Stationary.Measured.allowance θ,Stationary.Measured.allowance_pos hθ,?_⟩
  intro B U _ _ _ _ _ _ _ _ ρ J b G b₀ W T S τ δ D₀ h ht o decoder K₀ d₀ κ B₀ r₀ y
    hW hS hdec ho hbase hκ hu hk hr hc hup p σ h₀ I _ u d n c hw i₀
  obtain ⟨r,ha⟩ := hplace c (hw.bands ht') ht' i₀ T hS
  rw [eventually_curry_iff]
  filter_upwards [ha,h₀,hup r,hS.eventually (eventually_ge_atTop r)] with j ha' hj hup' hs
  obtain ⟨A,a,hA⟩ := ha'
  have hp := hbase j
  rw [Stationary.sensor_eq hdec (ho j)] at hp
  exact obtain_buffer_price (fun i => p (j,i)) σ (h j) ht (S j) j (K₀ j) hν b₀ hp hj hup'
    hκ hu hk hK hα hα' hr hc hχ hχ' hθ hP sy hallow hθ' ht' hw
    (Experiment.Reading.grouped_tight hW Δ m) (grouped hdec (ho j) r hs) c a hA

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end
