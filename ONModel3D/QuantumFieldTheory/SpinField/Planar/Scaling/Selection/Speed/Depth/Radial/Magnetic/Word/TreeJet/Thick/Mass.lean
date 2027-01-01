module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Surface

/-! The normalized wall prediction on a thin-ring fiber uses the actual pair of that same leg. A positive marker amplitude cancels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick

open Critical MeasureTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open Reference Recovery.Letter
open Recovery.Layer.Band (domain)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {I : Type} {Y : I → Observable}
    {G : Observable} {C D : ℝ}

open Reference Meet.Mixing
open Survey (Index span thickness shell referenceMass surface)
open Chain.Scale.Report.Gain.Carrier (reader)
open Recovery.Letter.Restart (Repeated)
open Real
open Block (width)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m g j L : ℕ} {P : Sensor (A × Tag.Bits) 0 L} {K : Channel (width m) (A × Tag.Bits)}
    {w : List Signal.Mark} {ζ : ℝ}
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀
local notation "R₀" => referenceMass (K := K) (g := g) (H := H₀) Tag.mark w (Reference.Sensor.draw (reader P) ν)
local notation "V₀" => Survey.sites K Y₀ w
local notation "draw₀" => Reference.Sensor.draw (reader P) ν
local notation "W" => mean draw₀ V₀
local notation "marks" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x


theorem mass (hν : IsFreeBoundaryState betaChi ν) (hc : Meet.Mixing.Interior K)
    (hr : Repeated L P.read) (hζ : 0 < ζ)
    (i : Index w) (o : Survey.Output Y₀ w (A × Tag.Bits) i) :
    W (fun x => Survey.singleDraw K Y₀ w i o x * Survey.marker K Y₀ marks w i x) /
      (W (Survey.singleDraw K Y₀ w i o) * √(W (Survey.reference K Y₀ marks w i))) =
    forecast ν (fun z => Meet.Mixing.Private.observe (reader P) V₀
      (Survey.singleDraw K Y₀ w i z)) (marker P m g j (w.get i) (R₀ i)) o := by
  have hf := Survey.surface_fibers (g := g) (H := H₀) P Tag.mark
    (fun i x => (Tag.abs_mark i x).le) w hν hc hr hζ
  have hi := Survey.surface_test P Tag.mark (fun i x => (Tag.abs_mark i x).le)
    m g H₀ (w.get i)
  rw [hf.marked i o,hf.pair i,sqrt_mul (sq_nonneg _),sqrt_sq hζ.le]
  rw [Survey.outcome_single K Y₀ w (reader P) ν i o (hi.integrable _)]
  rw [forecast,Meet.Mixing.Private.integral]
  simp only [marker,Pi.smul_apply,smul_eq_mul,← mul_assoc,mul_right_comm _ (√(R₀ i))⁻¹,
    integral_mul_const]
  rw [show W (Survey.singleDraw K Y₀ w i o) * ζ * √(R₀ i) =
      ζ * (W (Survey.singleDraw K Y₀ w i o) * √(R₀ i)) by ring,
    mul_div_mul_left _ _ hζ.ne']
  simp only [div_eq_mul_inv,mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick
end
