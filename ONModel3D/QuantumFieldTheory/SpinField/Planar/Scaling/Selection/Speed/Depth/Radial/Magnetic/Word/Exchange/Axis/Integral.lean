module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Sensors

/-! At the common physical layer the mixed test is a parent sensor at the axis and a child sensor at the prescribed displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis

open Critical Filter Finset Real MeasureTheory NonGaussian WordJet PowerSeries
open TreeJet
open Stress.Fixed Stress.Fixed.Construction
open Mesh.Root.Block (width width_pos center)
open Recovery.Letter
open Recovery.Letter.Restart (Repeated)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine width_combine one)
open Chain.Scale.Report.Gain.Carrier (reader)
open UniqueCFT.Report (Law)
open Survey (axis thickness span extentBox Index referenceMass)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {hν : IsFreeBoundaryState betaChi ν}
    {Z : Finset Site} {L m j g D E : ℕ}
    {P : Sensor (A × Tag.Bits) 0 L} {Q : Sensor (A × Tag.Bits) 0 (combine m L)}
    {K : Reference.Channel (width m) (A × Tag.Bits)}
    {F : TreeJet.Model (↥Z → A × Tag.Bits)} {w w' : List Signal.Mark}
    {p q : Reference.Letters (A × Tag.Bits)} {x : Site} {ζ c B H γ : ℝ}
    {ψ : RealTest} {e : Tag.Gain} {ξ τ : ℝ} {β : Group3 →* Equiv.Perm (A × Tag.Bits)}
    {u u' : Direction}

local notation "mark" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z
local notation "A₀" => A × Tag.Bits
local notation "V" => reader P
local notation "W" => reader Q

set_option maxHeartbeats 1100000 in
theorem physical (hc : Meet.Mixing.Interior K)
    (hp : Repeated L P.read) (hq : Repeated (combine m L) Q.read)
    (he : Q = (one P m (Meet.Terminal.rule hc)).output)
    (hF : Measured P ν F) (hD : 4 ≤ D)
    (hζ : 0 < ζ) {r r' : ℝ}
    (hu : coeff 0 u = (√(ζ^2*r))⁻¹) (hu' : coeff 0 u' = (√(ζ^2*r'))⁻¹)
    (hx : ‖x‖ ≤ 2*(width m:ℝ)) (hz : x ∈ Z)
    (hs : Entry.support K (0,{axis D}) ⊆ Z) (i : Fin 2) :
    coeff 0 (paired F (Expense.pointKernel (A × Tag.Bits) ⟨x,hz⟩) (Entry.sample K _ hs)
      (fun z => C (ζ*Tag.mark i z)*u')
      (fun z => C (ζ*Tag.mark i (z ⟨axis D,mem_singleton_self _⟩))*u)) =
      ∫ σ, ((√r')⁻¹ • Tag.average P i) (StatisticalMechanics.shift (width L • x) σ) *
        ((√r)⁻¹ • Tag.average Q i)
          (StatisticalMechanics.shift (axis (D*width (combine m L))) σ) ∂ν.toMeasure := by
  rw [zero_pair hF (Expense.point_uses _ _) (Entry.sample_uses hs) (apart hc hD hx)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [unit_scale hζ hu,unit_scale hζ hu']
  rw [point_value,block_value hc P hs (fun z => (√r)⁻¹*Tag.mark i z) σ,
    ← he,shifted_mean hp,shifted_mean hq,Magnet.scaled_axis]
  simp only [center,zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis
end
