module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.Layer

/-! Extend the units once using all active levels. On a subfamily
the field comparison still uses the original active unit, whereas
every exposed leg receives a common growth factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate

open NonGaussian Layer
open Free (Dose Legs)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {f : K → Dose}
    {U T η r A B : ℝ} {V m : K → ℝ} {a b : Site → ℝ} {d : ℕ}
    {P N : Legs} {X Y : List Site}

theorem Exposed.load (he : Exposed ν f U V a b d r A B P N X Y)
    (h : Ordered ν f U V m T η) :
    Probe.load (left ν f U V m a b T) (right ν f U V m a b T) P N =
      growth (cap T) ^ (P.length + N.length) * Probe.load a b P N := by
  have hp : Layer.Access ν f U V a b P N := {
    ha := he.access.ha
    hb := he.access.hb
    left := fun i hi => he.access.left i (List.mem_append.mpr (.inl hi))
    right := fun i hi => he.access.right i (List.mem_append.mpr (.inl hi))
    plain := fun i hi j hj => he.access.plain i (List.mem_append.mpr (.inl hi)) j
      (List.mem_append.mpr (.inl hj)) }
  have hl := (h.visible hp).load (cap T)
  rw [hp.load m] at hl
  exact hl

theorem Exposed.extend (he : Exposed ν f U V a b d r A B P N X Y)
    (h : Ordered ν f U V m T η) (hν : IsFreeBoundaryState betaChi ν) (s : Finset K) :
    Gate.Access (Free.edge ν) (Layer.total f s) (left ν f U V m a b T) (right ν f U V m a b T)
      (Link ν f (upper f U m a) (lower f V m b)) d r (growth (cap T) * A)
      (growth (cap T) * B) P N X Y := by
  have hv := h.visible he.access
  have hi := h.interior hν he.access.ha he.access.hb
  have hg := (growth_pos h.cap_nonneg).le
  have hl (x : Bool × Site) (hx : x ∈ P ++ pack X) :
      left ν f U V m a b T x.2 = growth (cap T) * a x.2 := by
    rw [left, extend_outside (hv.left x hx), he.access.upper_eq m hx]
  have hr (y : Bool × Site) (hy : y ∈ N ++ pack Y) :
      right ν f U V m a b T y.2 = growth (cap T) * b y.2 := by
    rw [right, extend_outside (hv.right y hy), he.access.lower_eq m hy]
  refine ⟨he.hr, mul_nonneg hg he.hA, mul_nonneg hg he.hB, he.lenP, he.lenN,
    (hi.family hν h.rate_le).allowed_sub (hi.allowed hv) s, ?_, ?_, ?_, ?_⟩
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate
