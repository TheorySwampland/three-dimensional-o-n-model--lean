module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Probe.Definition

/-! Each probe is visible with either orientation. Putting the two
orientations on different sheets imposes no bound on the bare diagonal
edge. Restricting to any subfamily preserves the resulting frame. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open NonGaussian
open Free (Dose Legs)

variable {K : Type} {ν : State} {f : K → Dose} {A T η r : ℝ} {B m : K → ℝ}
    {a b : Site → ℝ} {P N : Legs} {D : Set Site} {i : Site}

theorem Test.at_probe (ht : Test ν f A B a b P N D r) (hi : i ∈ D) :
    Access ν f A B a b [(true,i)] [(false,i)] := by
  refine ⟨ht.ha, ht.hb, ?_, ?_, ?_⟩
  · intro x hx j
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨ht.zero i hi j, ht.out i hi j⟩
  · intro x hx j
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨ht.zero i hi j, ht.back i hi j⟩
  simp

namespace Ordered

variable [Fintype K] [LinearOrder K] (h : Ordered ν f A B m T η)

include h

theorem test_values (ht : Test ν f A B a b P N D r) (hi : i ∈ D) :
    extend ν (Layer.total f Finset.univ) (upper f A m a) (lower f B m b) (cap T) i =
      growth (cap T) * a i ∧
    extend ν (Layer.total f Finset.univ) (lower f B m b) (upper f A m a) (cap T) i =
      growth (cap T) * b i := by
  have he := ht.at_probe hi
  have hv := h.visible he
  exact ⟨(extend_outside (hv.left _ List.mem_cons_self)).trans
    (congrArg (growth (cap T) * ·) (he.upper_eq m List.mem_cons_self)),
    (extend_outside (hv.right _ List.mem_cons_self)).trans
    (congrArg (growth (cap T) * ·) (he.lower_eq m List.mem_cons_self))⟩

theorem frame (hν : IsFreeBoundaryState betaChi ν) (ht : Test ν f A B a b P N D r)
    (s : Finset K) :
    Free.Frame ν (Layer.total f s)
      (extend ν (Layer.total f Finset.univ) (upper f A m a) (lower f B m b) (cap T))
      (extend ν (Layer.total f Finset.univ) (lower f B m b) (upper f A m a) (cap T))
      (testUnit T r) (Link ν f (upper f A m a) (lower f B m b)) P N D := by
  have hu := growth_pos h.cap_nonneg
  have hd := h.interior hν ht.ha ht.hb
  have hf := hd.family hν h.rate_le
  refine ⟨total_nonneg h.pos s, hf.scale_sub hν s, hf.sep_sub s,
    hf.allowed_sub (hd.allowed (h.visible ht.toAccess)) s, mul_pos hu ht.hr, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact (h.test_values ht hi).1.le.trans (mul_le_mul_of_nonneg_left (ht.a_le i hi) hu.le)
  · intro i hi
    exact (h.test_values ht hi).2.le.trans (mul_le_mul_of_nonneg_left (ht.b_le i hi) hu.le)
  · intro i hi j hj
    exact ⟨fun k => .inr (ht.zero i hi k), .inl (hf.active (Finset.subset_univ s) j hj)⟩
  · intro x hx i hi
    refine ⟨fun k => .inr (ht.zero i hi k), .inr (.inr ?_)⟩
    rw [ht.toAccess.upper_eq m hx, (ht.at_probe hi).lower_eq m List.mem_cons_self]
    exact ht.source x hx i hi
  · intro i hi y hy
    refine ⟨fun k => .inl (ht.zero i hi k), .inr (.inr ?_)⟩
    rw [(ht.at_probe hi).upper_eq m List.mem_cons_self, ht.toAccess.lower_eq m hy]
    exact ht.target y hy i hi

end Ordered
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer
