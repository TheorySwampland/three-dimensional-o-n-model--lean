module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Crossover
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pay the two open subdiagrams by the original one, with or without a new point whose side is determined by its center. -/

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

def seamFee (B : ℝ) (k : ℕ) (ε : ℝ) :=
  ((1+fee B k 1 (1/ε)) + (1+fee B k 1 (1/ε))) + seamCost B

def seamItems (k : ℕ) := (1+k)+(1+k)+4

theorem Divide.close {x y : Family} (d : Divide B s r v u w) (hB : 1 ≤ B)
    (hx : Cluster B k 1 ε (wide s) x) (hy : Cluster B k 1 ε (wide s) y) :
    Bill.Loss (seamItems k) 0 (seamFee B k ε) (bill B (join v x)+bill B (join u y)) (bill B w) :=
  ((hx.replace hB v).add (hy.replace hB u)).trans (d.loss hB)

namespace Cut

theorem seam (h : Cut A B w s n z) (ha : 16 ≤ A) :
    Bill.Loss (seamItems 1) 0 (seamFee B 1 (1/8))
      (bill B (pad (innerPart B s w) s) + bill B (pad (outerPart B h.ratio.base s w) s))
      (bill B w) :=
  (h.divide ha).close h.ratio.large.le (seed_wide B s) (seed_wide B s)

variable (h : Cut F.protect F.ratio.val w s n z) (hf : Fit F)
    {t t' : Pattern} (ht : Fits t) (ht' : Fits t') (hk : t.size ≤ k) (hk' : t'.size ≤ k)

include h hf ht ht' hk hk'

theorem price_left (hi : radius (q.1-s.1) < s.2.val) (hg : q.2.val ≤ s.2.val) :
    Bill.Loss (seamItems k) 0 (seamFee F.ratio.val k (F.ends.unit.val/8))
      (bill F.ratio.val (pad (join (innerPart F.ratio.val s w) (t.at F.ends.unit s)) q) +
        bill F.ratio.val (join (outerPart F.ratio.val F.ratio.property s w) (t'.at F.ends.unit s)))
      (bill F.ratio.val (pad w q)) := by
  rw [move_pad]
  exact (h.divide_left (by linarith only [hf.protect]) hi hg).close F.ratio_ge
    (ht.wide hf hk s) (ht'.wide hf hk' s)

theorem price_right (ho : s.2.val ≤ radius (q.1-s.1)) :
    Bill.Loss (seamItems k) 0 (seamFee F.ratio.val k (F.ends.unit.val/8))
      (bill F.ratio.val (pad (join (outerPart F.ratio.val F.ratio.property s w)
          (t.at F.ends.unit s)) q) +
        bill F.ratio.val (join (innerPart F.ratio.val s w) (t'.at F.ends.unit s)))
      (bill F.ratio.val (pad w q)) := by
  rw [move_pad,Bill.add_comm]
  exact (h.divide_right (by linarith only [hf.protect]) ho).close F.ratio_ge
    (ht'.wide hf hk' s) (ht.wide hf hk s)

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
