module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Menu

/-! Taking the square root of the actual reference mass cancels the common positive marker scale in the zeroth coefficient. -/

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

omit [MeasurableSingletonClass A] in
theorem mass_scale (K : Reference.Channel (width m) (A × Tag.Bits))
    (g j : ℕ) (w : List Signal.Mark) (p : Reference.Letters (A × Tag.Bits))
    (i : Index w) (ζ : ℝ) :
    referenceMass (K := K) (g := g) (H := thickness 4 j) (fun c z => ζ*Tag.mark c z) w p i =
      ζ^2*referenceMass (K := K) (g := g) (H := thickness 4 j) Tag.mark w p i := by
  simp only [referenceMass,Meet.Mixing.mean,Survey.reference,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem unit_scale (hζ : 0 < ζ) {r : ℝ} (hu : coeff 0 u = (√(ζ^2*r))⁻¹)
    (i : Fin 2) (z : A × Tag.Bits) :
    coeff 0 (C (ζ*Tag.mark i z)*u) = (√r)⁻¹*Tag.mark i z := by
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hζ.le] at hu
  rw [coeff_C_mul,hu,mul_inv]
  exact (show ζ*Tag.mark i z*(ζ⁻¹*(√r)⁻¹) =
      (ζ*ζ⁻¹)*((√r)⁻¹*Tag.mark i z) by ring).trans
    (by rw [mul_inv_cancel₀ hζ.ne',one_mul])

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem shifted_mean (hp : Repeated L P.read) (x : Site) (i : Fin 2) (r : ℝ) (σ : Ω) :
    (P.read σ x).mean (fun z => r*Tag.mark i z) =
      (r • Tag.average P i) (StatisticalMechanics.shift (center 0 L x) σ) := by
  rw [hp σ x,Law.mean_const_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis
end
