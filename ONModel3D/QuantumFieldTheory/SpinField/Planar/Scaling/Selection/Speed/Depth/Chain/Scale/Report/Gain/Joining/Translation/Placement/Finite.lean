module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Comparison

/-! A finite continuous rule on the placed tests converges in mean square on any common realization of the magnetic visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

open Carrier.Spin.Joint (FiniteReader)
open Selection.Letter.Packet.Field (origin probability)
open Recovery.Separation.Transfer (Square Vanishes)
open Recovery.Plane (Realization)
variable {Ξ Ω : Type} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {ρ : Measure Ξ} {ν : Measure Ω} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {μ : FieldLaw 2} {S : Set (Point 2)} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    {F : ℕ → Ω → Field 2} {D : Field 2 → Field 2}

def Fixed (p : Decoder I A) :=
  ∃ (J : Type) (_ : Fintype J) (u : J → I) (f : (J → ℝ) → Law A),
    (∀ a, Continuous fun y => (f y).mass a) ∧ ∀ x, p.law x = f (x ∘ u)

theorem Fixed.reader {p : Decoder I A} (h : Fixed p) (g : I → SpinTest 2) :
    FiniteReader (evaluation p g) := by
  obtain ⟨J,t,u,f,hf,he⟩ := h
  exact ⟨J,t,g ∘ u,f,hf,fun ω => he (values g ω)⟩

def Pulls (D : Field 2 → Field 2) := ∀ f : SpinTest 2, ∃ g : SpinTest 2, ∀ ω, D ω f = ω g

theorem probability_one (U : Reader A) (ω : Field 2) (a : A) :
    probability U {0} (fun _ => a) ω = (U.law ω).mass a := by
  let i : ↥({0} : Finset Site) := ⟨0,Finset.mem_singleton_self _⟩
  rw [probability,Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · exact congrArg (fun v : Law A => v.mass a) (origin U ω)
  exact fun j _ hj => (hj (Subtype.ext (Finset.mem_singleton.mp j.property))).elim

omit [IsProbabilityMeasure ν] in
theorem Fixed.square {p : Decoder I A} (h : Fixed p) (g : I → SpinTest 2)
    (r : Realization ρ ν μ π G F) (hd : Measurable D) (ht : Pulls D) (a : A) :
    Square ρ
      (fun n ξ => (p.law (values g (D (F n (π n ξ))))).mass a)
      (fun ξ => (p.law (values g (D (G ξ)))).mass a) := by
  have hl (f : SpinTest 2) : TendstoInMeasure ρ (fun n ξ => D (F n (π n ξ)) f)
      atTop (fun ξ => D (G ξ) f) := by
    obtain ⟨q,hq⟩ := ht f
    simp only [hq]
    exact r.limit q
  have hh := (h.reader g).square {0} (fun _ => a)
    (fun n => hd.comp ((r.measurable n).comp (r.mesh n).measurable))
    (hd.comp r.field.measurable) hl (tendsto_const_nhds (x := (1:ℝ)))
  simpa only [Function.comp_apply,one_smul,probability_one] using! hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
