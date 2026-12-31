module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Recursive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Encode

/-! Physical monomials of a juxtaposition of ordinary diagrams.
The source aperture and both affine scales are retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Window

open Network Network.Flow Critical Finset
open Slot (Mass Local point shrinkBy)
open Placement (stack place)
open Mobius.Table (monic)
open QFTInfra.Foundation (Point)

variable {κ : Type} {F : Network.Flow.Frame κ} {u q : ℝ}
    {g : Layout F u q} {n : ℕ}

theorem stack_plain (w : Fin n → Family) (h : ∀ i, Plain (w i)) :
    Plain (stack w) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih => exact (h 0).join (ih (fun i => w i.succ) (fun i => h i.succ))

def encoded (d : ℝ) (w : Family) := Mark.encode d (Mark.word ℝ w)

theorem encoded_stack (d : ℝ) (a : Spacing) (w : Fin n → Family) :
    encoded d (shrinkBy a (stack w)) = ∏ i, encoded d (shrinkBy a (w i)) := by
  induction n with
  | zero =>
    rw [prod_of_isEmpty,encoded,Mark.encode_word]
    exact Finset.prod_of_isEmpty (ι := Fin 0) _
  | succ n ih =>
    rw [stack,Mark.scale_join,Fin.prod_univ_succ,← ih (fun i => w i.succ)]
    rw [encoded,Mark.word_join,map_mul]
    rfl

theorem graph_plain (g : Layout F u q) {y : Sample} (hy : Good q y.2) :
    Plain (g.graph y).val := by
  rw [Layout.graph,g.diagram_val _ hy]
  exact fun _ => rfl

theorem placed_plain (g : Layout F u q) (r : Spacing) (z : Point 2)
    {y : Sample} (hy : Good q y.2) : Plain (place z r (g.graph y).val) := by
  intro i
  exact (Placement.marks_shift z _).trans (Mark.plain_scale r (graph_plain g hy) i)

theorem encode_place (g : Layout F u q) (d : ℝ) (a r : Spacing) (z : Point 2)
    {y : Sample} (hy : Good q y.2) :
    encoded d (shrinkBy a (place z r (g.graph y).val)) =
      emit g d (a*r) (a.val • z) y := by
  rw [Layout.graph,g.diagram_val _ hy,encoded,Mark.encode_word]
  let t := fun i => g.unitAt y.2 i
  let v := fun i => a.val • (r.val • y.2 i + z)
  change (∏ i, (a.val * (r.val * (t i).val))^d •
    (MvPolynomial.X (y.1.2 i,v i) : Mobius.Table)) = _
  rw [Finset.prod_smul]
  have hv : v = image (a*r) (a.val • z) y.2 := by
    funext i
    dsimp only [v]
    rw [smul_add,← mul_smul]
    rfl
  have he (i) : (a.val * (r.val * (t i).val))^d = (t i).val^d * (a*r).val^d := by
    rw [← mul_assoc,mul_comm,Real.mul_rpow (t i).property.le (mul_pos a.property r.property).le]
    rfl
  simp only [hv,he,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rfl

theorem encode_single (g : Layout F u q) (d : ℝ) (a : Spacing)
    {y : Sample} (hy : Good q y.2) :
    encoded d (shrinkBy a (g.graph y).val) = emit g d a 0 y := by
  have he : place 0 Frame.unit.2 (g.graph y).val = (g.graph y).val := by
    refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
    change Placement.shift 0 (((g.graph y).val.2 i).scale Frame.unit.2) = _
    have hz (x : Item) : Placement.shift 0 (x.scale Frame.unit.2) = x := by
      erw [scale_one one_pos]
      cases x <;> simp [Placement.shift]
    exact hz _
  have hf := encode_place g d a Frame.unit.2 0 hy
  rw [he,smul_zero,show a * Frame.unit.2 = a from Subtype.ext (mul_one _)] at hf
  exact hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Window
end
