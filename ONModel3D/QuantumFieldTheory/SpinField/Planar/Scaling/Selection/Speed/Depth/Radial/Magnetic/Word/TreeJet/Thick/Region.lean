module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Field

import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! The cost of changing from a normalized marker to the corresponding displaced spin is paid only under the infinite state. -/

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

open Block (width center region)
open Survey (span thickness district hub blocks)
open StatisticalMechanics (move)
open Layout (Room central diameter bias)
open Recovery.Layer.Band.Tree (combine)
variable {m j g H L N : ℕ} {a : Signal.Mark} {ρ : Spacing} {y : Site}
local notation "H₀" => thickness 4 j
local notation "Z" => center 0 L (Prod.fst a)
local notation "B" => span m g H₀ a L

open WallGate.Door (predict)
open Block (width_pos)
open Equator.Rigid (axialUnit)
open Selection.Observation.Estimate
open Equator.Window.Ramp.Budget.Plan.Scale (Growth)
open Survey (Index)
open Chain.Scale.Report.Gain.Carrier (reader)
open Real
variable {hν : IsFreeBoundaryState betaChi ν} {q : Spacing} {α M U κ c : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) (A × Tag.Bits)} {P : Sensor (A × Tag.Bits) 0 L}
    {w : List Signal.Mark} {k : ℕ}
local notation "R₀" => Survey.referenceMass (K := K) (g := g) (H := H₀) Tag.mark w (Reference.Sensor.draw (reader P) ν)
local notation "C₀" => M*(C*3)*(2*(C*Magnet.rangeFactor m g))


theorem first_moment (h : Meet.Marker.Second ν.toMeasure G C) (hc : 0 ≤ C) :
    (∫ σ, |G σ| ∂ν.toMeasure) ≤ C := by
  have hi : Integrable (fun σ => |G σ|^2) ν.toMeasure := by
    simp only [sq_abs]
    exact h.1.integrable_sq
  have he := OrderedPhase.Wick.abs_integral_mul_le_sqrt (f := fun σ => |G σ|)
    (g := fun _ => 1) hi (integrable_const _)
  simp only [mul_one,sq_abs,one_pow,integral_const,probReal_univ,one_smul,sqrt_one] at he
  exact (le_abs_self _).trans (he.trans (sqrt_le_iff.mpr ⟨hc,h.2⟩))

theorem region_error (h : Magnet.Menu hν K P g j w U κ c)
    (hcost : Cube.Cost ν D) (hD : 1 ≤ D) (hU : 1 ≤ U)
    (hb : 1 < width m) (hg : 8 ≤ g) (hh : 4 ≤ H₀)
    (hp : Contact.Parcel m g k j K w) (i : Index w)
    (hq : |q.val⁻¹ / width L - ((w.get i).2.1:ℝ)| ≤ 1)
    (hy : y-center 0 L (w.get i).1 ∈ box (10*width L)) :
    (∫ σ, |field hν m g j L (w.get i) q y σ -
      marker P m g j (w.get i) (R₀ i) σ| ∂ν.toMeasure) ≤ D*(U*exp (-c*j)) := by
  let F := fun i : Index w =>
    (√(R₀ i))⁻¹ • predict (span m g H₀ (w.get i) L) (Tag.average P (w.get i).2.2)
  let G := fun i : Index w => predict (span m g H₀ (w.get i) L)
    ((axialUnit hν q).val • Magnet.spinAt (y-center 0 L (w.get i).1) (w.get i).2.2)
  have hclear := Cube.clear hb (by omega : 0 < g) hh hp.gaps L
  have hu := hcost.difference (F := F) (G := G) (MeasurePreserving.id ν.toMeasure)
    hclear i (((h i q hq).2.2 _ hy (w.get i).2.2).2)
  simp_rw [abs_sub_comm (field _ _ _ _ _ _ _ _ _)]
  exact first_moment hu (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick
end
