module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Compensation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform compensation for the insertion ladder, both joined and disconnected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}

variable {t : Pattern}

theorem Fits.lower (ht : Fits t) (h : Fit F) (hk : t.size ≤ k) (q : Sphere) (n : ℕ) :
    Cluster F.ratio.val k 4 (F.ends.unit.val/F.ratio.val) (bottom F.ratio q n)
      (t.at F.ends.unit (bottom F.ratio q (n+1))) := by
  have hb := F.ratio.property
  have hl := (bottom_step F.ratio q n).trans_le
    (div_le_self (bottom F.ratio q n).2.property.le F.ratio_ge)
  have hu := ht.cluster h hk (bottom F.ratio q (n+1))
  refine ⟨hu.high,div_pos hu.low hb,(div_le_self hu.low.le F.ratio_ge).trans hu.ratio,
    hu.count,hu.size,fun i => (hu.center i).trans (mul_le_mul_of_nonneg_left hl (by norm_num)),
    fun i => ?_,fun i => (hu.last i).trans (mul_le_mul_of_nonneg_left hl (by norm_num))⟩
  change _ ≤ F.ends.unit.val * (bottom F.ratio q (n+1)).2.val
  rw [bottom_step,div_mul_eq_mul_div,mul_div_assoc]

def armCost (F : Frame κ) (k : ℕ) :=
  Line.innerCost F.ratio.val k 4 (F.ends.unit.val/F.ratio.val)

theorem Fits.arm (ht : Fits t) (h : Fit F) (hk : t.size ≤ k)
    (w : Family) (q : Sphere) (n : ℕ) :
    Bill.Loss (1+k+3) n (armCost F k+n*2)
      (bill F.ratio.val (join w (Flow.arm F.ratio F.ends.unit t q n)))
      (bill F.ratio.val (pad w q)) := by
  rw [arm_eq]
  exact (line_in F.ratio_ge q n).chain_in (ht.lower h hk q n) w

theorem Fits.pair (ht : Fits t) (h : Fit F) (hk : t.size ≤ k)
    (w : Family) (q : Sphere) (n : ℕ) :
    Bill.Loss (1+(1+k+3+1)) n (1+(armCost F k+2)+n*2)
      (bill F.ratio.val w + bill F.ratio.val (Flow.arm F.ratio F.ends.unit t q n))
      (bill F.ratio.val (pad w q)) :=
  product (vacuum (ht.arm h hk vacant q n)) w q

theorem Fits.crown (ht : Fits t) (h : Fit F) (hk : t.size ≤ k)
    (w : Family) (q : Sphere) (n : ℕ) :
    Bill.Loss (1+k+2) n (Line.outerCost F.ratio.val k 4 F.ends.unit.val+n*9)
      (bill F.ratio.val (join w (reachOut F.ratio F.ends.unit t (bottom F.ratio q 1) n)))
      (bill F.ratio.val (pad w q)) := by
  rw [crown_eq]
  exact (line_out F.ratio_ge q n).chain_out (ht.cluster h hk _) w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
