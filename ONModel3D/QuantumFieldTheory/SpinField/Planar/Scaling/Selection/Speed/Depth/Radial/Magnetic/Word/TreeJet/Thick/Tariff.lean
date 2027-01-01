module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow.Window

/-! A single charge controls all displacements and all directions of the original finite law. Only the physical state pays for the marker error. -/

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


open Filter
variable {ψ : RealTest} {e : Tag.Gain} {ξ τ : ℝ}

def Price (hν : IsFreeBoundaryState betaChi ν)
    (K : Channel (width m) (A × Tag.Bits)) (P : Sensor (A × Tag.Bits) 0 L)
    (g j : ℕ) (w : List Signal.Mark) (D c : ℝ) :=
  ∃ E > (0:ℝ), E ≤ D ∧ ∀ i : Index w, ∀ (q : Spacing) (y : Site),
    |q.val⁻¹ / width L - ((w.get i).2.1:ℝ)| ≤ 1 →
    y-center 0 L (w.get i).1 ∈ box (10*width L) →
    let a := w.get i
    let G := field hν m g j L a q y
    0 < Survey.referenceMass (K := K) (g := g) (H := thickness 4 j) Tag.mark w (Reference.Sensor.draw (reader P) ν) i ∧ Test G E ∧ DependsOn G
      (StatisticalMechanics.move (center 0 L a.1) (box (span m g (thickness 4 j) a L)) : Set Site) ∧
    E * exp (-((j:ℝ)^2)) +
      (∫ σ, |G σ - marker P m g j a (Survey.referenceMass (K := K) (g := g) (H := thickness 4 j) Tag.mark w (Reference.Sensor.draw (reader P) ν) i) σ| ∂ν.toMeasure) ≤ D * exp (-c*j)

theorem tariff (hν : IsFreeBoundaryState betaChi ν)
    (hm : 1 < width m) (hg : 8 ≤ g) (hf : Magnet.Correct ν ψ e ξ τ)
    (K : Channel (width m) (A × Tag.Bits)) :
    ∃ d ≥ 1, ∃ D ≥ (1:ℝ), ∃ c > (0:ℝ), ∀ᶠ j : ℕ in atTop,
      ∀ {L : ℕ} (P : Sensor (A × Tag.Bits) 0 L), d ≤ L → Chain.Admissible ν ψ e ξ τ P →
      ∀ {w : List Signal.Mark}, Contact.Parcel m g 0 j K w → Price hν K P g j w D c := by
  obtain ⟨d,hd,U,hU,c,hc,κ,_,hmenu⟩ := Magnet.menu hν Current.bounded_twist hf hm hg 0 K
  obtain ⟨α,C,_,_,ha,_,_,_⟩ := hf
  obtain ⟨H,hH,hp⟩ := Thermal.Exclusion.Wall.Prediction.pin Current.bounded_twist
  obtain ⟨M,hM,hcenter⟩ := Single.center_upper ha hH hp
  obtain ⟨V,hV,hcost⟩ := Cube.cost hν Current.bounded_twist
  have hC := ha.constant_pos
  let E := M*(C*3)*(2*(C*Magnet.rangeFactor m g))
  have hE : 0 < E := by unfold E Magnet.rangeFactor; positivity
  refine ⟨d,hd,E+V*U,le_add_of_nonneg_of_le hE.le (one_le_mul_of_one_le_of_one_le hV hU),
    c,hc,?_⟩
  filter_upwards [hmenu,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c),
    eventually_ge_atTop 80] with j hj hjc hlarge L P hl hP w hw
  have hh : 80 ≤ thickness 4 j := hlarge.trans ((Nat.le_max_right 1 j).trans
    (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _))
  have hu := hj.2 P hl hP hw
  refine ⟨E,hE,le_add_of_nonneg_right (by positivity),?_⟩
  intro i q y hq hy
  obtain ⟨hz,ht,hs⟩ := field_test hm hg hh hw ha hcenter hM i hq hy hu
  refine ⟨hz,ht,hs,?_⟩
  have he := region_error hu hcost hV hU hm hg hj.1 hw i hq hy
  rw [add_mul,mul_assoc V U]
  exact add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right hjc (Nat.cast_nonneg (α := ℝ) j)])) hE.le) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick
end
