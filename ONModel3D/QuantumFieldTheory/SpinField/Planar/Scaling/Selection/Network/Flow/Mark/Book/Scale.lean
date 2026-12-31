module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Arm

/-! Moving the innermost sphere one place also moves every subsequent sphere. The last erasure then occurs one step below the unit sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J)

variable [Fintype κ] (D : Module.End J (κ → J)) (F : Frame κ)

open Letter.Period.Magnetic.Short (lens lens_val)
open Slot (ValidLocal Local shrinkBy)
open QFTInfra.Foundation (radius)

variable {F L} {r : J} {w : Family} {u γ : ℝ} {η : Wide}

omit [Fintype κ] in
theorem scale_lens (F : Frame κ) (n : ℕ) : Slot.scale F n = lens F.ratio n := by
  apply Subtype.ext
  rw [Slot.scale_val,lens_val,inv_pow]

theorem motion_lens (B : Spacing) (n : ℕ) :
    motion (lens B 1) (0,lens B n) = (0,lens B (n+1)) := by
  refine Prod.ext (smul_zero _) (Subtype.ext ?_)
  change (lens B 1 * lens B n).val = _
  rw [spacing_mul,lens_val,lens_val,lens_val,pow_one,pow_succ']

theorem sphere_lens (B : Spacing) (n : ℕ) :
    sphere B (0,lens B (n+1)) n = motion (lens B 1) Frame.unit := by
  refine Prod.ext (smul_zero _).symm (Subtype.ext ?_)
  change (lens B (n+1)).val * B.val^n = (lens B 1).val * 1
  rw [lens_val,lens_val,pow_succ',mul_assoc,inv_pow,inv_mul_cancel₀
    (pow_ne_zero _ B.property.ne'),pow_one]

variable {b D}

theorem packet_lens (he : F.ends = b.ends) (hd : ∀ y, gram F L (D y) = y)
    (hc : Dilates (moment L) F.ratio r) (x : Space J) (n : ℕ) :
    b.packet L D F.ratio (0,lens F.ratio n) ((radial J F.ratio^(n+1)) x) n =
      (panel F L D hd).marked n x := by
  let a := lens F.ratio 1
  let u := panel F L D hd
  induction n with
  | zero =>
    rw [packet,pow_one,Chain.marked,Renew.marked,pow_zero,mul_one]
    rfl
  | succ n ih =>
    have hh : u.marked (n+1) x = u.T (u.rest (u.marked n x)) := by
      change (u.T * (u.rest * u.T)^(n+1)) x = _
      rw [pow_succ']
      rfl
    rw [packet,sphere_lens,← motion_lens,pow_succ']
    change b.erase L D (motion a Frame.unit)
      (b.packet L D F.ratio (motion a (0,lens F.ratio n))
        (move J a ((radial J F.ratio^(n+1)) x)) n) = u.marked (n+1) x
    rw [← b.move_packet L a D (hc.move 1),ih,← b.move_erase L a D (hc.move 1),
      erase_unit L D he hd,hh]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
