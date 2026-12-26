module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.Schedule

/-! One connection to the outer layers. For a neutral inner group
we estimate both orientations. For a negative surplus only the
original orientation is needed. The number of unused layers does
not enter the cost. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate

open NonGaussian Layer
open Free (Dose Legs)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {f : K → Dose}
    {U T η r A B : ℝ} {V m : K → ℝ} {a b : Site → ℝ} {d : ℕ}
    {P N : Legs} {X Y : List Site}

theorem cost_nonneg {L : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (d l j : ℕ) : 0 ≤ cost d L r A B l j := by
  unfold cost fee
  positivity

namespace Exposed

variable (he : Exposed ν |f| U V a b d r A B P N X Y)
    (h : Ordered ν |f| U V m T η) (hν : IsFreeBoundaryState betaChi ν) (hf : Signed f)

include he h hν hf

private theorem price_le (s : Finset K) {t : ℝ} (ht : 0 ≤ t) :
    Free.mass ν |Layer.total f s| *
        (t * cost d (3 * cap T) r (growth (cap T) * A) (growth (cap T) * B) X.length Y.length) *
        Probe.load (left ν |f| U V m a b T) (right ν |f| U V m a b T) P N ≤
      t * expense d T r A B X.length Y.length (P.length + N.length) *
        Probe.load a b P N * Layer.vacuum ν f s := by
  have hg := (growth_pos h.cap_nonneg).le
  have hl := load_nonneg (fun i => (he.access.ha i).le) (fun i => (he.access.hb i).le) P N
  have hc := cost_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) h.cap_nonneg)
    he.hr (mul_nonneg hg he.hA) (mul_nonneg hg he.hB) d X.length Y.length
  rw [he.load h]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (he.vacuum h hν hf s)
    (mul_nonneg ht hc)) (mul_nonneg (pow_nonneg hg _) hl)).trans_eq ?_
  unfold expense
  ring

theorem neutral (he' : Exposed ν |f| U V a b d r A B P N Y X)
    (hlen : X.length = Y.length) (s : Finset K) :
    |Layer.read ν f s (P ++ pack X) (N ++ pack Y) -
      Layer.read ν f s P N * (siteMoment ν X Y).re| ≤
      2 * expense d T r A B X.length Y.length (P.length + N.length) *
        Probe.load a b P N := by
  have hx := he.extend h hν s
  have hy := he'.extend h hν s
  rw [← total_abs f s h.disjoint] at hx hy
  have hm := free_neutral hν (he.schedule h hν s) hx hy hlen
  rw [Layer.read,Layer.read,div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos (vacuum_pos ν f s),
    div_le_iff₀ (vacuum_pos ν f s)]
  exact hm.trans (he.price_le h hν hf s (by norm_num))

theorem excess (hlen : X.length < Y.length) (s : Finset K) :
    |Layer.read ν f s (P ++ pack X) (N ++ pack Y)| ≤
      expense d T r A B X.length Y.length (P.length + N.length) *
        Probe.load a b P N := by
  have hx := he.extend h hν s
  rw [← total_abs f s h.disjoint] at hx
  have hm := free_excess hν (he.schedule h hν s) hx hlen
  have hb := he.price_le h hν hf s zero_le_one
  rw [one_mul,one_mul] at hb
  rw [Layer.read,abs_div,abs_of_pos (vacuum_pos ν f s),div_le_iff₀ (vacuum_pos ν f s)]
  exact hm.trans hb

end Exposed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate
