module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Aperture.Mark

/-! Widening a token preserves its visited support. Extend a test in the opposite direction by zero outside the smaller carrier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start (Source Token Recipe includeCell drop Insertion Channel damp width)
open Acceleration.Support (Space Fiber)
open Precision.Seed (Bare Mark Embeds embed project)
open scoped Classical Topology

variable {κ : Type} {G : Frame κ} {η θ : Wide} {u₁ u r B₁ B : ℝ}
    {X Y : Finset Site} {k l n : ℕ}
    (hu : u₁ ≤ u)
    {D : Bare G u₁ r X η θ B₁} {Q : Bare G u r X η θ B}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Source G u₁ r θ V} {T : Source G u r θ V}

set_option maxHeartbeats 900000

open Acceleration.Start (chart tag entry measurable_chart measurable_tag)
open Acceleration.Support (Carrier measurable_carrier unit)
open Precision.Seed (valid reduce restrict)
open Network.Flow.Mark.Tree (nodes mem_nodes)
variable {a : Wide}

def grow (w : Token G u₁ r X) : Token G u r X :=
  ⟨w.val,w.property.1,w.property.2.enlarge hu Subset.rfl⟩

theorem measurable_grow :
    Measurable (grow (G := G) (r := r) (X := X) hu) :=
  measurable_subtypeVal.subtype_mk

def interior (u₁ : ℝ) : Set (Token G u r X) :=
  {w | Carrier G u₁ r (tag w) (chart w).val}

theorem interior_measurable (u₁ : ℝ) :
    MeasurableSet (interior (G := G) (u := u) (r := r) (X := X) u₁) := by
  have he : interior (G := G) (u := u) (r := r) (X := X) u₁ =
      ⋃ Y : Finset Site, tag ⁻¹' {Y} ∩ (Subtype.val ∘ chart) ⁻¹'
        {w | Carrier G u₁ r Y w} := by
    ext x
    simp only [interior,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_preimage,
      Set.mem_singleton_iff,Set.mem_ofPred_eq,Function.comp_apply]
    constructor
    · exact fun h => ⟨_,rfl,h⟩
    rintro ⟨_,rfl,h⟩
    exact h
  rw [he]
  exact MeasurableSet.iUnion fun Y =>
    (measurable_tag (measurableSet_singleton Y)).inter
      ((measurable_subtypeVal.comp measurable_chart) (measurable_carrier G u₁ r Y))

def shrinkTo (u₁ : ℝ) (w : Token G u r X) : Token G u₁ r X :=
  if h : w ∈ interior u₁ then ⟨w.val,w.property.1,h⟩
  else entry (empty_subset X) (unit G u₁ r ∅)

theorem shrinkTo_measurable (u₁ : ℝ) :
    Measurable (shrinkTo (G := G) (u := u) (r := r) (X := X) u₁) := by
  let f : ↥(interior (G := G) (u := u) (r := r) (X := X) u₁) → Token G u₁ r X :=
    fun z => ⟨z.val.val,z.val.property.1,z.property⟩
  have hf : Measurable f :=
    (measurable_subtypeVal.comp measurable_subtypeVal).subtype_mk
  exact hf.dite (measurable_const (a := entry (empty_subset X) (unit G u₁ r ∅)))
    (interior_measurable u₁)

def extended (_hu : u₁ ≤ u) (f : Table.Map (Token G u₁ r X)) : Table.Map (Token G u r X) :=
  N.pull (shrinkTo u₁) (fun w => if w ∈ interior u₁ then 1 else 0) (shrinkTo_measurable u₁)
    (Measurable.ite (interior_measurable u₁) measurable_const measurable_const)
    zero_le_one (fun _ => by split <;> simp) f

theorem extended_grow (f : Table.Map (Token G u₁ r X)) (x : Token G u₁ r X) :
    extended hu f (grow hu x) = f x := by
  have hx : grow hu x ∈ interior u₁ := x.property.2
  rw [extended,N.pull_apply,ite_eq_left hx,one_mul,shrinkTo,dite_eq_left hx]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture
end
