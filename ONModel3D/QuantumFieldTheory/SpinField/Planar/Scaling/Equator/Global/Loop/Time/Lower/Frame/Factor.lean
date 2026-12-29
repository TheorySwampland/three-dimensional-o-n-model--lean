module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Frame.Factor
import Mathlib.Tactic.FinCases

/-! A product of five phases implementing the original four-hole action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory ProbabilityTheory Filter
open Recovery.Plane.Arm.Product (Chart Refinement joint)
open scoped Classical

variable {C X A Y : Type*} [MeasurableSpace C] [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSpace Y] [StandardBorelSpace X]
    {q : Chart (Fin 4) C X} {p : Chart (Fin 5) A Y}

variable (r : Refinement q p parts) {f : C → Phase}

private def edge (f : C → Phase) (i : Fin 4) (z : A × Y) : Circle :=
  f (r.base z.1) i (rim r i z.1 z.2)

private theorem measurable_edge (hf : Measurable f) (i : Fin 4) :
    Measurable (edge r f i) :=
  (measurable_from_prod_countable_left (f := fun w : Phase × ℕ => w.1 i w.2)
    (fun j => (measurable_pi_apply j).comp (measurable_pi_apply i))).comp
      ((hf.comp (r.measurable_base.comp measurable_fst)).prodMk (measurable_rim r i))

private theorem middle_split {v w : A × Y → Circle} (hv : Measurable v) (hw : Measurable w)
    (hf : Measurable f) (he : ∀ᵐ a ∂p.base, ∀ᵐ x ∂p.slot 0 a, ∀ᵐ y ∂p.slot 1 a,
      core r f (a,x,y) = v (a,x) * w (a,y)) :
    ∀ᵐ z ∂p.law, core r f (z.1,z.2 0,z.2 1) = v (z.1,z.2 0) * w (z.1,z.2 1) := by
  have hm : MeasurableSet {z : A × (Fin 5 → Y) |
      core r f (z.1,z.2 0,z.2 1) = v (z.1,z.2 0) * w (z.1,z.2 1)} := by
    have hi (i : Fin 5) : Measurable (fun z : A × (Fin 5 → Y) => z.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact measurableSet_eq_fun ((measurable_core r hf).comp
      (measurable_fst.prodMk ((hi 0).prodMk (hi 1))))
      ((hv.comp (measurable_fst.prodMk (hi 0))).mul
        (hw.comp (measurable_fst.prodMk (hi 1))))
  apply (p.law_ae hm).mpr
  filter_upwards [he] with a ha
  apply pair_lift (fun i => p.slot i a) _ ha
  exact measurableSet_eq_fun ((measurable_core r hf).comp
    (measurable_const.prodMk measurable_id))
    ((hv.comp (measurable_const.prodMk measurable_fst)).mul
      (hw.comp (measurable_const.prodMk measurable_snd)))

/-- After refining the original support, the action is a product of five
measurable, single-slot phases. -/
theorem factored [StandardBorelSpace Y] [Nonempty Y] (h : Sections q) (high : Bool)
    (hs : p.Slices (splitPair high)) (hf : Admissible q f) :
    ∃ g : Fin 5 → A × Y → Circle, (∀ i, Measurable (g i)) ∧
      ∀ᵐ z ∂p.law, weight q f (r.map z) =
        g 0 (z.1,z.2 0) * g 1 (z.1,z.2 1) * g 2 (z.1,z.2 2) *
          g 3 (z.1,z.2 3) * g 4 (z.1,z.2 4) := by
  obtain ⟨v,w,hv,hw,he⟩ := rank_one p.base (p.slot 0) (p.slot 1)
    (measurable_core r hf.measurable) (cross_ratio r h high hs hf)
  refine ⟨![v,w,edge r f 1,edge r f 2,edge r f 3],?_,?_⟩
  · intro i
    fin_cases i
    · exact hv
    · exact hw
    · exact measurable_edge r hf.measurable 1
    · exact measurable_edge r hf.measurable 2
    · exact measurable_edge r hf.measurable 3
  · filter_upwards [middle_split r hv hw hf.measurable he] with z hz
    change value (f (r.base z.1)) (numbers q (r.base z.1) (r.map (z.1,z.2)).2) = _
    rw [refined_numbers]
    exact congrArg (fun t => t * edge r f 1 (z.1,z.2 2) * edge r f 2 (z.1,z.2 3) *
      edge r f 3 (z.1,z.2 4)) hz

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
