module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Stamp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Direction
import Mathlib.Tactic.Abel

/-! Use the physical period as the shortest integration interval. A long step and a fixed change of unit then have a common aligned bottom without any divisibility condition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Drift

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open WordJet
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)

def earlier (g : Sphere) (m : ℕ) := resize (F.finer m) g

theorem earlier_zero (g : Sphere) : earlier F g 0 = g := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change (F.period^0)⁻¹ * g.2.val = _
  rw [pow_zero,inv_one,one_mul]

theorem earlier_add (g : Sphere) (i m : ℕ) :
    earlier F (earlier F g i) m = earlier F g (i+m) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change (F.period^m)⁻¹ * ((F.period^i)⁻¹ * g.2.val) = (F.period^(i+m))⁻¹ * g.2.val
  rw [← mul_assoc,← mul_inv,Nat.add_comm,pow_add]

theorem earlier_sink (g : Sphere) (n : ℕ) :
    earlier F g (n*F.long) = F.sink n g := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change (F.period^(n*F.long))⁻¹ * g.2.val = F.ratio.val^(-(n:ℤ)) * g.2.val
  rw [zpow_neg,zpow_natCast,Nat.mul_comm,pow_mul]
  rfl

theorem earlier_phase (g : Sphere) (n : ℕ) :
    F.octave (earlier F g n).2.val = F.octave g.2.val - (n:ℤ) := by
  change F.octave ((F.period^n)⁻¹ * g.2.val) = _
  rw [← zpow_natCast,← zpow_neg,Time.octave_scale,sub_eq_add_neg,add_comm]

omit [Algebra ℝ J] in
theorem swap (w : ℕ → J) (k m : ℕ) :
    ∑ i ∈ range k, (w i - w (i+m)) =
      ∑ j ∈ range m, (w j - w (j+k)) := by
  have h : (∑ j ∈ range m, w j) + (∑ i ∈ range k, w (i+m)) =
      (∑ i ∈ range k, w i) + (∑ j ∈ range m, w (j+k)) := by
    rw [show (fun i => w (i+m)) = fun i => w (m+i) by
          funext i; rw [Nat.add_comm],
        show (fun i => w (i+k)) = fun i => w (k+i) by
          funext i; rw [Nat.add_comm],← sum_range_add,← sum_range_add,Nat.add_comm]
  rw [sum_sub_distrib,sum_sub_distrib,sub_eq_sub_iff_add_eq_add]
  exact h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Drift
end
