module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Extension

/-! Pay for the crossing of a short pair through the exposed
layers. Both orientations occur in the balanced case. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

namespace Through
open Collision Collision.Replica Collision.Replica.Gate Collision.Replica.Layer
open Collision.Replica.Free (Dose Legs)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {f : K → Dose}
    {U T η r A B : ℝ} {V m : K → ℝ} {a b : Site → ℝ} {d : ℕ}
    {P N : Legs} {X Y : List Site}

variable (he : Exposed ν |f| U V a b d r A B P N X Y)
    (h : Ordered ν |f| U V m T η) (hν : Active ν) (hf : Signed f)

include he h hν hf

private theorem price_le (s : Finset K) {t : ℝ} (ht : 0 ≤ t) :
    Replica.Free.mass ν |Replica.Layer.total f s| *
        (t * cost d (3 * cap T) r (growth (cap T) * A) (growth (cap T) * B) X.length Y.length) *
        Probe.load (left ν |f| U V m a b T) (right ν |f| U V m a b T) P N ≤
      t * expense d T r A B X.length Y.length (P.length + N.length) *
        Probe.load a b P N * Replica.Layer.vacuum ν f s := by
  have hg := (growth_pos h.cap_nonneg).le
  have hl := load_nonneg (fun i => (he.access.ha i).le) (fun i => (he.access.hb i).le) P N
  have hc := cost_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) h.cap_nonneg)
    he.hr (mul_nonneg hg he.hA) (mul_nonneg hg he.hB) d X.length Y.length
  rw [he.load h]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (vacuum_bound he h hν hf s)
    (mul_nonneg ht hc)) (mul_nonneg (pow_nonneg hg _) hl)).trans_eq ?_
  unfold expense
  ring

theorem neutral (he' : Exposed ν |f| U V a b d r A B P N Y X)
    (hlen : X.length = Y.length) (s : Finset K) :
    |Replica.Layer.read ν f s (P ++ Gate.pack X) (N ++ Gate.pack Y) -
      Replica.Layer.read ν f s P N * (siteMoment ν X Y).re| ≤
      2 * expense d T r A B X.length Y.length (P.length + N.length) *
        Probe.load a b P N := by
  have hx := extension he h hν s
  have hy := extension he' h hν s
  rw [← total_abs f s h.disjoint] at hx hy
  have hm := free_neutral hν (schedule he h hν s) hx hy hlen
  rw [Replica.Layer.read,Replica.Layer.read,div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos (vacuum_pos ν f s),
    div_le_iff₀ (vacuum_pos ν f s)]
  exact hm.trans (price_le he h hν hf s (by norm_num))

theorem excess (hlen : X.length < Y.length) (s : Finset K) :
    |Replica.Layer.read ν f s (P ++ Gate.pack X) (N ++ Gate.pack Y)| ≤
      expense d T r A B X.length Y.length (P.length + N.length) *
        Probe.load a b P N := by
  have hx := extension he h hν s
  rw [← total_abs f s h.disjoint] at hx
  have hm := free_excess hν (schedule he h hν s) hx hlen
  have hb := price_le he h hν hf s zero_le_one
  rw [one_mul,one_mul] at hb
  rw [Replica.Layer.read,abs_div,abs_of_pos (vacuum_pos ν f s),div_le_iff₀ (vacuum_pos ν f s)]
  exact hm.trans hb

end Through

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
