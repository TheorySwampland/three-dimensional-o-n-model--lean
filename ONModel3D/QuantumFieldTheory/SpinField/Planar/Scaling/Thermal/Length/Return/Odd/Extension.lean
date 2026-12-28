module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate

/-! Extend units outside the active levels and then restrict the
active schedule to surviving layers. The same row enters both
operations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

namespace Through
open Collision Collision.Replica Collision.Replica.Gate Collision.Replica.Layer
open Collision.Replica.Free (Dose Legs)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {f : K → Dose}
    {U T η r A B : ℝ} {V m : K → ℝ} {a b : Site → ℝ} {d : ℕ}
    {P N : Legs} {X Y : List Site}

theorem extension (he : Exposed ν f U V a b d r A B P N X Y)
    (h : Ordered ν f U V m T η) (hν : Active ν) (s : Finset K) :
    Gate.Access (Replica.Free.edge ν) (Replica.Layer.total f s) (left ν f U V m a b T) (right ν f U V m a b T)
      (Link ν f (upper f U m a) (lower f V m b)) d r (growth (cap T) * A)
      (growth (cap T) * B) P N X Y := by
  have hv := h.visible he.access
  have hi := h.interior_active hν he.access.ha he.access.hb
  have hg := (growth_pos h.cap_nonneg).le
  have hl (x : Bool × Site) (hx : x ∈ P ++ Gate.pack X) :
      left ν f U V m a b T x.2 = growth (cap T) * a x.2 := by
    rw [left, extend_outside (hv.left x hx), he.access.upper_eq m hx]
  have hr (y : Bool × Site) (hy : y ∈ N ++ Gate.pack Y) :
      right ν f U V m a b T y.2 = growth (cap T) * b y.2 := by
    rw [right, extend_outside (hv.right y hy), he.access.lower_eq m hy]
  refine ⟨he.hr, mul_nonneg hg he.hA, mul_nonneg hg he.hB, he.lenP, he.lenN,
    (hi.family_active hν h.rate_le).allowed_sub (hi.allowed hv) s, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hl (true,x) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x, hx, rfl⟩)))).trans_le
      (mul_le_mul_of_nonneg_left (he.plus x hx) hg)
  · intro y hy
    exact (hr (true,y) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y, hy, rfl⟩)))).trans_le
      (mul_le_mul_of_nonneg_left (he.minus y hy) hg)
  · intro x hx e y hy
    rw [hl x (List.mem_append.mpr (.inl hx))]
    exact (he.leg x hx e y hy).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (he.access.ha _).le (growth_one_le h.cap_nonneg)) he.hr)
  · intro x hx y hy
    obtain ⟨j, _, hj⟩ := (total_ne h.pos s x).mp hx
    have hx' := (total_ne h.pos Finset.univ x).mpr ⟨j, Finset.mem_univ j, hj⟩
    rw [left, extend_active hx']
    exact (he.field j x hj y hy).trans (mul_le_mul_of_nonneg_right (h.le_upper a hj) he.hr)

private theorem rate_cap (h : Ordered ν f U V m T η) (s : Finset K) :
    ∑ j ∈ s, rate T m j ≤ cap T :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    fun j _ _ => h.rate_nonneg j).trans h.rate_le

theorem schedule (he : Exposed ν |f| U V a b d r A B P N X Y)
    (h : Ordered ν |f| U V m T η) (hν : Active ν) (s : Finset K) :
    Replica.Free.Schedule ν |Replica.Layer.total f s| 0 (left ν |f| U V m a b T) (right ν |f| U V m a b T)
      (cap T) 0 (Link ν |f| (upper |f| U m a) (lower |f| V m b)) := by
  have H := (h.interior_active hν he.access.ha he.access.hb).family_active hν h.rate_le
  have hc := total_cost H.cost s
  have ht := rate_cap h s
  rw [total_abs f s H.disjoint]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [add_zero]
    exact H.scale_sub_active hν s
  · exact ⟨h.cap_nonneg, hc.total.trans ht,
      fun i => (hc.plus i).trans (mul_le_mul_of_nonneg_right ht (H.scale.ha i).le),
      fun i => (hc.minus i).trans (mul_le_mul_of_nonneg_right ht (H.scale.hb i).le)⟩
  · exact ⟨le_rfl, by simp, by simp [Replica.Free.row], by simp [Replica.Free.row]⟩
  · rw [add_zero]
    exact H.sep_sub s
  · exact fun _ _ _ hj => (hj rfl).elim
  · exact fun _ _ hi _ => (hi rfl).elim

theorem vacuum_bound (he : Exposed ν |f| U V a b d r A B P N X Y)
    (h : Ordered ν |f| U V m T η) (hν : Active ν)
    (hf : Signed f) (s : Finset K) :
    Replica.Free.mass ν |Replica.Layer.total f s| ≤ Real.exp (4 * cap T ^ 2) * Replica.Layer.vacuum ν f s := by
  have H := (h.interior_active hν he.access.ha he.access.hb).family_active hν h.rate_le
  rw [total_abs f s H.disjoint, ← vacuum_abs_active hν hf s]
  have h₀ := (total_cost H.cost s).nonneg
  have h₁ := rate_cap h s
  have hv := vacuum_pos ν |f| s
  refine (H.vacuum_le_active hν s).trans ?_
  gcongr

end Through

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
