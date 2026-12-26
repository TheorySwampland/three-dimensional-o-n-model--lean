module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.Layer

/-! Restrict the ordered family to the surviving layers, keeping the
units of the full family. The second field in the schedule is zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate

open NonGaussian Layer
open Free (Dose Legs)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {f : K → Dose}
    {U T η r A B : ℝ} {V m : K → ℝ} {a b : Site → ℝ} {d : ℕ}
    {P N : Legs} {X Y : List Site}

private theorem rate_cap (h : Ordered ν f U V m T η) (s : Finset K) :
    ∑ j ∈ s, rate T m j ≤ cap T :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    fun j _ _ => h.rate_nonneg j).trans h.rate_le

theorem Exposed.schedule (he : Exposed ν |f| U V a b d r A B P N X Y)
    (h : Ordered ν |f| U V m T η) (hν : IsFreeBoundaryState betaChi ν) (s : Finset K) :
    Free.Schedule ν |Layer.total f s| 0 (left ν |f| U V m a b T) (right ν |f| U V m a b T)
      (cap T) 0 (Link ν |f| (upper |f| U m a) (lower |f| V m b)) := by
  have H := (h.interior hν he.access.ha he.access.hb).family hν h.rate_le
  have hc := total_cost H.cost s
  have ht := rate_cap h s
  rw [total_abs f s H.disjoint]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [add_zero]
    exact H.scale_sub hν s
  · exact ⟨h.cap_nonneg, hc.total.trans ht,
      fun i => (hc.plus i).trans (mul_le_mul_of_nonneg_right ht (H.scale.ha i).le),
      fun i => (hc.minus i).trans (mul_le_mul_of_nonneg_right ht (H.scale.hb i).le)⟩
  · exact ⟨le_rfl, by simp, by simp [Free.row], by simp [Free.row]⟩
  · rw [add_zero]
    exact H.sep_sub s
  · exact fun _ _ _ hj => (hj rfl).elim
  · exact fun _ _ hi _ => (hi rfl).elim

theorem Exposed.vacuum (he : Exposed ν |f| U V a b d r A B P N X Y)
    (h : Ordered ν |f| U V m T η) (hν : IsFreeBoundaryState betaChi ν)
    (hf : Signed f) (s : Finset K) :
    Free.mass ν |Layer.total f s| ≤ Real.exp (4 * cap T ^ 2) * Layer.vacuum ν f s := by
  have H := (h.interior hν he.access.ha he.access.hb).family hν h.rate_le
  rw [total_abs f s H.disjoint, ← vacuum_abs hν hf s]
  have h₀ := (total_cost H.cost s).nonneg
  have h₁ := rate_cap h s
  have hv := vacuum_pos ν |f| s
  refine (H.vacuum_le hν s).trans ?_
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate
