module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Tone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Datum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Base

/-! Pull a scalar Taylor reading from the weight-normalized slice back to every legal diagram on the period lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Print

open Network.Flow Network.Flow.Mark
open Network.Flow.Mark.Book (entry key apply_entry)
open Speed.Depth.Radial.Magnetic.Word
open MvPowerSeries Matrix
open scoped Classical

variable {κ R J : Type} [Fintype κ] [CommRing R] [Algebra ℝ R]
    [CommRing J] [Algebra ℝ J] {F : Network.Flow.Frame κ}
    {L : Space R →ₗ[R] R} {U : Space J →ₗ[J] J} {φ : R →+* J}


open Network.Flow.Slot (shrinkBy tuned_shrink)
open Critical (Spacing)

variable {ι : Type} [Fintype ι] {η : Wide} {o : F.Tables}
    {x : (ι → ℝ) → Network.Table.Map F.Tone}
    {t : Trace ι J} {Y : Family → J}

omit [Fintype κ] in
theorem diagram_empty {w : Family} (hw : w.1 = 0) : t.diagram o η x w = 1 := by
  have he : datum o η x w = fun _ => 1 := by
    funext z
    rw [datum,Network.Flow.value,ite_eq_left hw]
  rw [Trace.diagram,he,t.fixed,map_one]

omit [Fintype κ] in
theorem diagram_nonempty (hx : AnalyticAt ℝ x 0)
    (hr : ∀ i, t.take (fun z => x z i) = scaled F Y η.val i)
    {w : Family} (hn : w.1 ≠ 0) (hw : Legal F.protect F.ratio.val w.2) (ht : F.Tuned w) :
    t.diagram o η x w = Y (shrink F.ratio.val F.period F.period_pos w) := by
  let d := Network.Flow.step F.period F.period_pos (-period F.ratio.val F.period w)
  let v := shrinkBy d w
  have hv : Legal F.protect F.ratio.val v.2 := (legal_scale d _).mpr hw
  have hb : 1 ≤ breadth F.ratio.val v.2 ∧ breadth F.ratio.val v.2 < F.period :=
    shrink_breadth F.ratio_ge F.period_gt hn
  let i : F.Tone := ⟨⟨v,hv,hb⟩,tuned_shrink F (p := -period F.ratio.val F.period w) rfl ht⟩
  have he : datum o η x w = fun z => Layer.load F η.val i * x z i := by
    funext z
    rw [datum,Network.Flow.value,ite_eq_right hn]
    change load F.ratio.val F.cost η.val w * out _ (η.width,i.val.val) = _
    rw [out_apply,F.put_apply]
    exact congrArg (· * x z i) (load_scale F.ratio.val F.cost η.val w d).symm
  have ha : AnalyticAt ℝ (fun z => x z i) 0 := ((Network.Table.eval i).analyticAt _).comp hx
  rw [Trace.diagram,he,t.const_mul _ ha,hr]
  exact unweight F Y η.val i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Print
end
