module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.First

/-! A larger angular update sees the point field and its displaced small-wall projection identically. -/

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


open QFTInfra.LatticeMaximalCorrelation renaming shift → push
variable {r : ℕ}

def origin (hν : IsFreeBoundaryState betaChi ν) (q : Spacing) (i : Fin 2) : Observable :=
  (axialUnit hν q).val • Magnet.spinAt 0 i

theorem origin_bounded (hν : IsFreeBoundaryState betaChi ν) (q : Spacing) (i : Fin 2) :
    IsBoundedObservable (origin hν q i) :=
  (IsBoundedObservable.of_continuous (Magnet.continuous_spinAt 0 i)).smul _

theorem project (hν : IsFreeBoundaryState betaChi ν) (q : Spacing)
    (hh : 80 ≤ H₀) (hy : dist Z y ≤ 10*(width L:ℝ)) (hr : 4*B ≤ r) :
    predict r (field hν m g j L a q y ∘ StatisticalMechanics.shift (-y)) =
      predict r (origin hν q a.2.2) := by
  let X := (axialUnit hν q).val • Magnet.spinAt (y-Z) a.2.2
  have hx : IsBoundedObservable X :=
    (IsBoundedObservable.of_continuous (Magnet.continuous_spinAt _ _)).smul _
  have hz : Z-y ∈ box (10*width L) := by
    rw [mem_box_norm,← dist_eq_norm,Nat.cast_mul,Nat.cast_ofNat]
    exact hy
  have ht : 20*width L ≤ B := Layout.large_span m g hh a L
  have hB := Survey.span_positive m g (by omega : 4 ≤ H₀) a L
  have hv : field hν m g j L a q y ∘ StatisticalMechanics.shift (-y) =
      push (Z-y) (predict B X) := by
    funext σ
    change predict B X (StatisticalMechanics.shift Z (StatisticalMechanics.shift (-y) σ)) = _
    refine congrArg (predict B X) ?_
    funext x
    simp only [StatisticalMechanics.shift,QFTInfra.LatticeMaximalCorrelation.translate]
    exact congrArg σ (by abel)
  have he : origin hν q a.2.2 = push (Z-y) X := by
    funext σ
    change (axialUnit hν q).val * (σ 0).val a.2.2 =
      (axialUnit hν q).val * (σ (Z-y+(y-Z))).val a.2.2
    rw [show Z-y+(y-Z) = 0 by abel]
  rw [hv,he]
  exact Stress.Fixed.Gap.Screen.Flow.push_tower hx hz (by omega : B + 10*width L ≤ r) hB

theorem replace (hν : IsFreeBoundaryState betaChi ν) (q : Spacing)
    (hh : 80 ≤ H₀) (hy : dist Z y ≤ 10*(width L:ℝ)) (hr : 4*B ≤ r)
    (μ : ProbabilityMeasure Ω) (hg : IsBoundedObservable G)
    (hf : Test (field hν m g j L a q y) C) :
    wallReading μ (G - origin hν q a.2.2) r =
      wallReading μ (G - field hν m g j L a q y ∘ StatisticalMechanics.shift (-y)) r := by
  have he := hf.comp (StatisticalMechanics.continuous_shift (-y)).measurable
  have ht : IsBoundedObservable (field hν m g j L a q y ∘ StatisticalMechanics.shift (-y)) :=
    ⟨he.1,C,he.2⟩
  refine integral_congr_ae (.of_forall fun σ => congrArg abs ?_)
  let p := updateLaw betaChi (box (r-1)) σ
  change (∫ τ, (G - origin hν q a.2.2) τ ∂p.toMeasure) = (∫ τ, _ ∂p.toMeasure)
  rw [integral_sub' (hg.integrable p) ((origin_bounded ..).integrable p),
    integral_sub' (hg.integrable p) (ht.integrable p)]
  exact congrArg (fun x => (∫ τ, G τ ∂p.toMeasure) - x) (congrFun (project hν q hh hy hr) σ).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick
end
