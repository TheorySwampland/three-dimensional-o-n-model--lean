module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Column

/-! Translate the four inner words together. A compensating translation
on the outside depends on the shrinking ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading

open Network Network.Flow
open Mark (Space moment Similar word placeLeg)
open Letter.Period.Magnetic.Short (lens)
open Slot (shrinkBy)
open Critical (Spacing)
open QFTInfra.Foundation (Point)

variable {L : Space ℝ →ₗ[ℝ] ℝ} {B : Spacing} {w : Family}

def place (q : Sphere) (w : Family) : Family :=
  ⟨w.1,fun i => Sum.inl (placeLeg q (w.2 i).pin)⟩

theorem place_center (q : Sphere) (w : Family) (i : Fin (place q w).1) :
    ((place q w).2 i).center = q.1 + q.2.val • (w.2 i).center := by
  change (placeLeg q (w.2 i).pin).1 = _
  cases w.2 i <;> rfl

theorem place_interior (q : Sphere) (hw : Mark.Interior w) : Mark.Interior (place q w) := by
  refine ⟨fun _ => rfl,?_⟩
  intro i j he
  dsimp only at he
  rw [place_center,place_center] at he
  exact hw.2 (smul_right_injective _ q.2.property.ne' (add_left_cancel he))

theorem place_word (q : Sphere) (w : Family) :
    Mark.affine ℝ q (word ℝ w) = word ℝ (place q w) := by
  rw [Mark.affine_product]
  rfl

def remote (q : Sphere) (B : Spacing) (k n : ℕ) : Sphere :=
  ((lens B n).val • q.1,⟨q.2.val * B.val^k,mul_pos q.2.property (pow_pos B.property _)⟩)

theorem commute (q : Sphere) (B : Spacing) (k n : ℕ) (w : Family) :
    word ℝ (place (remote q B k n) (shrinkBy (lens B (n+k)) w)) =
      word ℝ (shrinkBy (lens B n) (place q w)) := by
  have he : (remote q B k n).2 * lens B (n+k) = lens B n * q.2 := by
    apply Subtype.ext
    change q.2.val * B.val^k * (B.val⁻¹)^(n+k) = (B.val⁻¹)^n * q.2.val
    rw [pow_add,inv_pow,inv_pow]
    have : 0 < B.val := B.property
    field_simp
  unfold word
  refine Finset.prod_congr rfl fun i _ => ?_
  refine congrArg (Mark.token ℝ) ?_
  change placeLeg (remote q B k n) ((w.2 i).scale (lens B (n+k))).pin =
    (Item.scale (lens B n) (Sum.inl (placeLeg q (w.2 i).pin))).pin
  rcases w.2 i with ⟨x,t,j⟩ | ⟨x,t,j⟩
  all_goals
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change (lens B n).val • q.1 + (remote q B k n).2.val • ((lens B (n+k)).val • x) =
        (lens B n).val • (q.1 + q.2.val • x)
      rw [smul_add,smul_smul,smul_smul]
      exact congrArg (fun z : Spacing => (lens B n).val • q.1 + z.val • x) he
    change (remote q B k n).2 * (lens B (n+k) * t) = lens B n * (q.2*t)
    exact Subtype.ext (by
      change (remote q B k n).2.val * ((lens B (n+k)).val * t.val) =
        (lens B n).val * (q.2.val * t.val)
      rw [← mul_assoc,← mul_assoc]
      exact congrArg (fun z : Spacing => z.val * t.val) he)

theorem change (hs : Similar L) (q : Sphere) (B : Spacing) (k n : ℕ) (I O : Family) :
    read (moment L) B I O (n+k) =
      read (moment L) B (place q I) (place (remote q B k n) O) n := by
  rw [read,read,moment,moment,Mark.word_join,Mark.word_join,← hs (remote q B k n),
    map_mul,place_word,place_word,commute]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading
end
