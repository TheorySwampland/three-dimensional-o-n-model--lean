module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Link

/-! Compute the complete prediction cost by regrouping along the
exterior fibers. The identity uses the full absolute variation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset Reference Carrier
open Meet.Reading (project)
open scoped Classical

namespace Passage

variable {A X : Type} {V W I : Finset Site}

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype X] {p : Letters A} {q : X → ℝ} {f : X → Trace.Pattern A V}

theorem Presents.cost (h : Presents q f p) (hp : Trace.Strict p) (hw : W ⊆ V) (hi : I ⊆ W) :
    Trace.cost univ q (project (sdiff_subset : V \ I ⊆ V) ∘ f)
      (project (hi.trans hw) ∘ f) (project (sdiff_subset_sdiff hw (Subset.refl I))) =
        discrepancy p hw I := by
  let a := project (hi.trans hw) ∘ f
  let u := project (sdiff_subset : V \ I ⊆ V) ∘ f
  let g := project (A := A) (sdiff_subset_sdiff hw (Subset.refl I))
  let G (z : Trace.Pattern A (V \ I)) (b : Trace.Pattern A I) :=
    |Trace.conditional univ q u a z b - Trace.conditional univ q (g ∘ u) a (g z) b|
  let H (y : Trace.Pattern A (V \ I) × Trace.Pattern A I) := entries p (V \ I) y.1 * G y.1 y.2
  calc
    _ = ∑ z, entries p (V \ I) z * ∑ b, G z b :=
      (h.crop sdiff_subset) (fun z => ∑ b, G z b)
    _ = ∑ y, H y := by simp only [Fintype.sum_prod_type,H,mul_sum]
    _ = ∑ x, H (partition (hi.trans hw) x) := ((partition (hi.trans hw)).sum_comp H).symm
    _ = _ := by
      refine sum_congr rfl fun x _ => ?_
      let z : Trace.Pattern A (V \ I) := project sdiff_subset x
      let b := project (hi.trans hw) x
      have he : Trace.conditional univ q u a z b = Carrier.inside p V I x :=
        h.conditional (Subset.refl V) (hi.trans hw) x
      have hs : Trace.conditional univ q (g ∘ u) a (g z) b = Carrier.inside p W I (project hw x) :=
        h.conditional hw hi x
      change entries p (V \ I) z * |Trace.conditional univ q u a z b -
        Trace.conditional univ q (g ∘ u) a (g z) b| = _
      have hz := hp (V \ I) z
      have hx : entries p (V \ I) z * Carrier.inside p V I x = entries p V x := by
        rw [mul_comm,Carrier.inside]
        exact div_mul_cancel₀ _ hz.ne'
      rw [he,hs,← abs_of_pos hz,← abs_mul,mul_sub,hx]
      rfl

end Passage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
