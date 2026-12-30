module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Record.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Record.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.Actual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Turn.Sensor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Masked

/-! Use one stationary model for the readings at every fixed distance
before the records. The model is chosen after the physical cluster law
and before the distance to the records. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Filter MeasureTheory NonGaussian Critical Reference
open Chain (axis)
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Outer)
open Recovery.Layer.Band (Tree.combine)
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {b L : ℕ} {l : Ultrafilter ℕ} {j : ℕ → ℕ} {D M : ℕ → ℝ}

/-- Choose a geometric subchain of the prescribed chain and a matching
sensor whose fixed translates converge to the same stationary model. -/
theorem Peak.realize (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (hb : 0 < b)
    (h : Peak ν b L l j D M) (ha : Tendsto j l (axis ν S p Q b L)) {η : ℝ} (hη : 0 < η) :
    ∃ (A : Type) (_ : Fintype A) (_ : MeasurableSpace A) (_ : MeasurableSingletonClass A) (_ : Nonempty A)
      (Δ : ℝ) (m : ℕ) (v : Model Q Δ m A), Outer v ∧ 0 < m ∧
      ∀ t : ℕ, ∃ (κ δ : ℝ) (R : ℕ → ℕ) (q : ℕ → Letters A) (P : ∀ i, Sensor A 0 (R i)),
        Sequence ν v κ δ M l R D q P ∧ δ ≤ η ∧
          ∀ᶠ i in (l : Filter ℕ),
            D i ≤ height ν 2 (Tree.combine (Chain.radius m 0 t) (R i)) ∧
            height ν 4 (Tree.combine (Chain.radius m 0 t) (R i)) ≤ M 4 * D i := by
  obtain ⟨A,fa,ma,sa,na,ρ,c,ψ,hψ,e,ξ,τ,θ,δ,a,q,r,n,ε,d,f,F,hF,g,
    hε,hi,had,hg,_,_,_,_,_,_,_,_,_,hact⟩ := Nearby.actual hν hS hp hQ hw hη
  obtain ⟨s,hs,hm,hRule,_,v,_,hletter,_,hword,_,_,hv,_⟩ :=
    ((eventually_gt_atTop 0).and ((Chain.radius_top hb 0).eventually hact)).exists
  let m := Chain.radius b 0 s
  let z := (width m:ℝ)^(Equator.Law.dimension p Q)
  obtain ⟨L',j',h',ha'⟩ := h.thin ha hs
  obtain ⟨κ,_,_,hrep⟩ := reported hRule hm L'
  obtain ⟨N,hN⟩ := eventually_atTop.mp hrep
  refine ⟨A × Tag.Bits,inferInstance,inferInstance,inferInstance,inferInstance,_,m,v,hv,hm,fun t => ?_⟩
  obtain ⟨u,hu,hu',hmove,hD,hlast⟩ := h'.earlier t N
  let q' i := letters hν S hF ψ ξ g m z a L' (u i)
  let P i := masked hν hS hF hψ.interior (accepted ν g m z a L') ξ g m z a L' (u i)
  refine ⟨κ,ε,fun i => Chain.radius m L' (u i),q',P,?_,hε,hlast⟩
  refine ⟨fun i => hN _ (hu i),fun i => homogeneous hν hS hF hψ.interior ξ g m z a L' (u i),
    ?_,?_,(Chain.radius_top hm L').comp hu',h.size,hD⟩
  · intro V x
    refine ((hword L' (-(t:ℤ)) V x).comp ha').congr' ?_
    filter_upwards [hmove] with i hi'
    simp only [Function.comp_apply,q',hi',z,m]
  · intro i w σ y x
    rw [hletter]
    exact masked_turn hν hS hF hψ.interior had hi hg _ ξ m z a L' (u i) w σ y x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
