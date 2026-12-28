module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Probe.Frame

/-! Restriction of the layer family, its reflected comparison scale,
and the frame of external probes along an active free row. -/

public section
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return (Active)

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Family

open Free (Dose Legs)
open NonGaussian

variable {K : Type} [Fintype K] {ν : State} {f : K → Dose} {a b : Site → ℝ}
    {u : K → ℝ} {S : Site → Site → Prop} {P N : Legs} {s t : Finset K} {j : K}
    (h : Family ν f a b u S)
include h

theorem scale_sub_active (hν : Active ν) (s : Finset K) :
    Free.Scale ν (total f s) a b :=
  h.scale.of_le_active hν (total_mono h.pos (Finset.subset_univ s))

theorem schedule_active (hν : Active ν) (hj : j ∉ s) :
    Free.Schedule ν (total f s) (f j) a b (∑ k ∈ s, u k) (u j) S := by
  classical
  have he : total f s + f j = total f (insert j s) := by rw [total_insert f hj, add_comm]
  refine ⟨?_, total_cost h.cost s, h.cost j, ?_, ?_, ?_⟩
  · rw [he]
    exact h.scale_sub_active hν _
  · rw [he]
    exact h.sep_sub _
  · intro x y hx hy
    obtain ⟨k,hk,hkx⟩ := (total_ne h.pos s x).mp hx
    exact h.apart k j (fun h => hj (h ▸ hk)) x y hkx hy
  · intro x y hx hy
    obtain ⟨k,hk,hky⟩ := (total_ne h.pos s y).mp hy
    exact h.apart j k (fun h => hj (h.symm ▸ hk)) x y hx hky

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Family

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open NonGaussian
open Free (Dose Legs)

variable {K : Type} [Fintype K] {ν : State} {f : K → Dose} {a b : Site → ℝ}
    {u : K → ℝ} {U : ℝ} {P N : Legs} {d : ℕ}

theorem Interior.family_active (h : Interior ν f a b u) (hν : Active ν)
    (hu : ∑ j, u j ≤ U) :
    Family ν f (extend ν (Layer.total f Finset.univ) a b U)
      (extend ν (Layer.total f Finset.univ) b a U) u (Link ν f a b) := by
  have hU := (Finset.sum_nonneg fun j _ => h.nonneg j).trans hu
  exact ⟨h.pos,h.scale_active hν hu,h.separated_active hν hU,h.cost_active hν hU,h.disjoint,h.apart_link⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open NonGaussian
open Free (Dose Legs)

variable {K : Type} {ν : State} {f : K → Dose} {A T η r : ℝ} {B m : K → ℝ}
    {a b : Site → ℝ} {P N : Legs} {D : Set Site} {i : Site}

namespace Ordered

variable [Fintype K] [LinearOrder K] (h : Ordered ν f A B m T η)

include h

theorem frame_active (hν : Active ν) (ht : Test ν f A B a b P N D r)
    (s : Finset K) :
    Free.Frame ν (Layer.total f s)
      (extend ν (Layer.total f Finset.univ) (upper f A m a) (lower f B m b) (cap T))
      (extend ν (Layer.total f Finset.univ) (lower f B m b) (upper f A m a) (cap T))
      (testUnit T r) (Link ν f (upper f A m a) (lower f B m b)) P N D := by
  have hu := growth_pos h.cap_nonneg
  have hd := h.interior_active hν ht.ha ht.hb
  have hf := hd.family_active hν h.rate_le
  refine ⟨total_nonneg h.pos s, hf.scale_sub_active hν s, hf.sep_sub s,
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
