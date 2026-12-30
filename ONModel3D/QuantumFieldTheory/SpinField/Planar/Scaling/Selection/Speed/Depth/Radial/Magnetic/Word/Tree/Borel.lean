module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Tone

/-! Every actual reading is Borel as a function of the marked
label. No continuity of the underlying lattice expectations is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree

open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open scoped Topology
open Network.Eliminate (low)

variable {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)]
    (hν : IsFreeBoundaryState betaChi ν)
    (e : OrthonormalBasis κ ℝ (low Q Δ d)) (F : ∀ i, κ → Test i) (G : ℕ → κ → Outer)

theorem measurable_read (R : Spacing) (T : ℝ) (hA : 2 ≤ A) (hB : A^2 < (B:ℝ)) (s : Shape) :
    Measurable fun x : Drawing A B s => read hν e F G R T A B x.val := by
  classical
  let c := fun x : Drawing A B s => code R T B x.val
  let g := fun z : Code s => if h : ∃ x, c x = z then
    read hν e F G R T A B h.choose.val else 0
  have he : (fun x : Drawing A B s => read hν e F G R T A B x.val) = g ∘ c := by
    funext x
    have hx : ∃ y, c y = c x := ⟨x,rfl⟩
    simp only [Function.comp_apply,g,dite_eq_left hx]
    exact same_read hν e F G hx.choose_spec.symm x.property hx.choose.property
  rw [he]
  exact (measurable_of_countable g).comp (measurable_code R T hA hB)

def atTone (R : Spacing) (T A : ℝ) (B : ℕ) (Φ : Flow.Frame κ) (t : Φ.Tone) : ℝ :=
  read hν e F G R T A B (drawing t.val.val)

theorem measurable_atTone (R : Spacing) (T : ℝ) (hA : 2 ≤ A) (hB : A^2 < (B:ℝ))
    (Φ : Flow.Frame κ) (hΦ : Φ.protect = A) (hb : Φ.ratio.val = (B:ℝ)) :
    Measurable (atTone hν e F G R T A B Φ) := by
  have ha : 1 < A := lt_of_lt_of_le one_lt_two hA
  have hb' : 1 ≤ (B:ℝ) := hb ▸ (show 1 ≤ Φ.ratio.val from one_le_pow₀ Φ.period_gt.le)
  have ht (t : Φ.Tone) : Flow.Legal A B t.val.val.2 := by
    rw [← hb,← hΦ]
    exact t.val.property.1
  have hm : Measurable fun t : Φ.Tone =>
      (⟨t.val.val,ht t⟩ : {w : Flow.Family // Flow.Legal A B w.2}) :=
    (measurable_subtypeVal.comp measurable_subtypeVal).subtype_mk
  exact (Flow.measurable_drawn ha hb' hB
    (F := fun _ => read hν e F G R T A B) (measurable_read hν e F G R T hA hB)).comp hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree
end
