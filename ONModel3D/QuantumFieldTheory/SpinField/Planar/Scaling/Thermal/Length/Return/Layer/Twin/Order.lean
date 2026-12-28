module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Descent.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Twin.Basic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Twin.Row
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Twin.Order

/-! Reflection of the layer order in each active free row. Both halves
of a reflected layer are measured at that row's temperature. -/

public section
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return (Active)

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

namespace Layer

open Free (Dose edge mirrorDose mirrorDose_apply)

variable {ν : State} {K : Type} {f : K → Dose}

theorem edge_mirror_active (hν : Active ν) (i : Fin 3) (k : ℤ) (x y : Site) :
    edge ν (axisReflection i k x) (axisReflection i k y) = edge ν x y := by
  have hz : siteMoment ν [] [] = 1 := by simp [siteMoment]
  simpa [Free.mirrorLegs,Thermal.Length.Return.Odd.physical_zero hν,tags,hz,hν.siteMoment_singleton,edge] using
    hν.physical_mirror i k 0 [(true,x)] [(true,y)]

theorem edge_comm_active (hν : Active ν) (x y : Site) :
    edge ν x y = edge ν y x := by
  rw [edge,edge,← neg_sub x y,hν.twoPoint_neg]

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open NonGaussian
open Free (Dose edge mirrorDose mirrorDose_apply mirrorDose_support)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {ν : State}

theorem mirror_row_active (hν : Active ν) (i : Fin 3) (k : ℤ) (v : Dose) (x : Site) :
    (∑ y ∈ (mirrorDose i k v).support, edge ν x y * mirrorDose i k v y) =
      ∑ y ∈ v.support, edge ν (axisReflection i k x) y * v y := by
  have hi : Function.Involutive (axisReflection i k) := fun _ => by simp [axisReflection]
  rw [mirrorDose_support, Finset.sum_image hi.injective.injOn]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mirrorDose_apply, hi y, ← edge_mirror_active hν i k (axisReflection i k x) y, hi x]

variable {K : Type} [Fintype K] [LinearOrder K] {i : Fin 3} {k : ℤ}
    {f : K → Dose} {A T η : ℝ} {B m : K → ℝ}

theorem Ordered.twin_sum_active (hp : Ordered ν f A B m T η) (_hν : Active ν)
    (_ha : Across ν i k f A B) (j : K) :
    ∑ x ∈ (twin i k f j).support, twin i k f j x * A * B j ≤ twice m j := by
  rw [twin, sum_add, mirror_sum, twice, two_mul]
  exact add_le_add (hp.total j) (hp.total j)

theorem Ordered.twin_row_active (hp : Ordered ν f A B m T η) (hν : Active ν)
    (ha : Across ν i k f A B) (j : K) (x : Site) (hx : twin i k f j x ≠ 0) :
    ∑ y ∈ (twin i k f j).support, edge ν x y * twin i k f j y ≤ twice m j := by
  rw [twin, row_add, mirror_row_active hν, twice, two_mul]
  rcases (twin_ne_iff hp.pos i k j x).mp hx with hx | hx
  · exact add_le_add (hp.row j _ hx) (hp.across_row ha j x hx)
  · exact add_le_add (hp.across_row ha j _ (by simpa [axisReflection] using hx)) (hp.row j x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Ordered

open NonGaussian
open Free (Dose edge)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {f : K → Dose}
    {A T η : ℝ} {B m : K → ℝ} {i : Fin 3} {k : ℤ}

private theorem twin_apart_active (h : Ordered ν f A B m T η) (hν : Active ν)
    (ha : Across ν i k f A B) (j l : K) (hne : j ≠ l) (x y : Site)
    (hx : twin i k f j x ≠ 0) (hy : twin i k f l y ≠ 0) : edge ν x y ≤ A * B l / 4 := by
  rcases (twin_ne_iff h.pos i k j x).mp hx with hx|hx <;>
    rcases (twin_ne_iff h.pos i k l y).mp hy with hy|hy
  · rw [← edge_mirror_active hν i k x y]
    exact h.apart j l hne _ _ hx hy
  · have he := ha.apart j l _ _ hx hy
    rw [show axisReflection i k (axisReflection i k x) = x by simp [axisReflection]] at he
    exact he
  · rw [← edge_mirror_active hν i k x y]
    exact ha.apart j l _ _ hx hy
  · exact h.apart j l hne _ _ hx hy

theorem twin_ordered_active (h : Ordered ν f A B m T η) (hν : Active ν)
    (ha : Across ν i k f A B) (hm : ∀ j, m j ≤ 1/16)
    (ht : η * (2*T) * Real.exp (8*(2*T)) ≤ 1/4) :
    Ordered ν (twin i k f) A B (twice m) (2*T) η where
  pos j := by
    intro x
    rw [twin_apply]
    exact add_nonneg (h.pos j _) (h.pos j _)
  ha := h.ha
  hb := h.hb
  hm j := mul_nonneg zero_le_two (h.hm j)
  small j := by
    unfold twice
    linarith only [hm j]
  bound := by
    unfold twice
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h.bound zero_le_two
  leak := h.leak
  tiny := ht
  total := h.twin_sum_active hν ha
  row := h.twin_row_active hν ha
  disjoint := h.twin_disjoint ha
  apart := h.twin_apart_active hν ha
  order := h.order

theorem twin_abs_ordered_active (h : Ordered ν |f| A B m T η) (hν : Active ν)
    (ha : Across ν i k f A B) (hf : Signed f) (hm : ∀ j, m j ≤ 1/16)
    (ht : η * (2*T) * Real.exp (8*(2*T)) ≤ 1/4) :
    Ordered ν |twin i k f| A B (twice m) (2*T) η := by
  rw [twin_abs i k hf]
  exact h.twin_ordered_active hν ha.abs hm ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Ordered

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer

alias edge_mirror := Collision.Replica.Layer.edge_mirror_active
alias edge_comm := Collision.Replica.Layer.edge_comm_active
alias mirror_row := Collision.Replica.Layer.mirror_row_active
alias Ordered.twin_sum := Collision.Replica.Layer.Ordered.twin_sum_active
alias Ordered.twin_row := Collision.Replica.Layer.Ordered.twin_row_active
alias Ordered.twin_ordered := Collision.Replica.Layer.Ordered.twin_ordered_active
alias Ordered.twin_abs_ordered := Collision.Replica.Layer.Ordered.twin_abs_ordered_active

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer
