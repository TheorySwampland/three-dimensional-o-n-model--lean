module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow.Leg

/-! Fix the actual displacement of a point inside its own thin wall. Predict the displaced spin in the exact axial unit. -/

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


def field (hν : IsFreeBoundaryState betaChi ν) (m g j L : ℕ)
    (a : Signal.Mark) (q : Spacing) (y : Site) : Observable :=
  predict (span m g (thickness 4 j) a L) ((axialUnit hν q).val •
    Magnet.spinAt (y-center 0 L a.1) a.2.2) ∘ StatisticalMechanics.shift (center 0 L a.1)

def marker (P : Sensor (A × Tag.Bits) 0 L) (m g j : ℕ)
    (a : Signal.Mark) (u : ℝ) : Observable :=
  (√u)⁻¹ • Survey.surface P Tag.mark m g (thickness 4 j) a

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem marker_test (P : Sensor (A × Tag.Bits) 0 L) (m g j : ℕ)
    (a : Signal.Mark) {u : ℝ} (hu : 0 < u) :
    Test (marker P m g j a u) (√u)⁻¹ := by
  have h := Survey.surface_test P Tag.mark (fun i x => (Tag.abs_mark i x).le) m g (thickness 4 j) a
  exact ⟨measurable_const.mul h.1,fun σ => by
    change |(√u)⁻¹ * _| ≤ _
    rw [abs_mul,abs_of_pos (by positivity : 0 < (√u)⁻¹)]
    exact mul_le_of_le_one_right (by positivity) (h.2 σ)⟩

theorem field_test (hb : 1 < width m) (hg : 8 ≤ g) (hh : 80 ≤ H₀)
    (hp : Contact.Parcel m g k j K w) (ha : Growth ν α C)
    (hc : Magnet.UniformCenter ν M) (hm : 0 < M) (i : Index w)
    (hq : |q.val⁻¹ / width L - ((w.get i).2.1:ℝ)| ≤ 1)
    (hy : y-center 0 L (w.get i).1 ∈ box (10*width L))
    (h : Magnet.Menu hν K P g j w U κ c) :
    let a := w.get i
    0 < R₀ i ∧ Test (field hν m g j L a q y) C₀ ∧
      DependsOn (field hν m g j L a q y) (StatisticalMechanics.move
        (center 0 L a.1) (box (span m g H₀ a L)) : Set Site) := by
  intro a
  let x := y-center 0 L a.1
  let n := span m g H₀ a L
  obtain ⟨hl,hu,_,_⟩ := Magnet.span_size hb hg (by omega : 4 ≤ H₀) hp i L
  have ht : 20*width L ≤ n := Layout.large_span m g hh a L
  have hw := width_pos L
  have hx : x ∈ box (n/2) := Critical.Cut.box_subset (by omega : 10*width L ≤ n/2) hy
  obtain ⟨hr,hs,_⟩ := Magnet.distance hl hu (by omega : 2*width L ≤ n) hq
  have he := Magnet.unit_bound hν q ha (by omega : 1 ≤ n) hr hs
  obtain ⟨hz,_,hv⟩ := h i q hq
  obtain ⟨htest,_⟩ := hv x hy a.2.2
  refine ⟨hz,⟨htest.1.measurable.comp (StatisticalMechanics.continuous_shift _).measurable,fun σ => ?_⟩,?_⟩
  · rw [field,Function.comp_apply,Magnet.scaled,Pi.smul_apply,smul_eq_mul,abs_mul,
      abs_of_pos (axialUnit hν q).property]
    refine (mul_le_mul_of_nonneg_left
      (Magnet.remote ha hc hm (by omega : 2 ≤ n) hx _ _) (axialUnit hν q).property.le).trans ?_
    rw [mul_left_comm]
    have := ha.constant_pos
    exact mul_le_mul_of_nonneg_left he (by positivity)
  intro σ τ heq
  refine htest.2.1 fun z hz => heq _ ?_
  rw [Finset.mem_coe,Block.mem_move_box,add_sub_cancel_left]
  exact mem_box_norm.mp hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick
end
