module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Twin.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Twin.Row

/-! Reflect each ring without changing its place in the order. The two
pieces at a given level share one cost, twice the original one. Separation
between opposite sides uses the same weight as on the original side. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Ordered

open NonGaussian
open Free (Dose edge)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {f : K → Dose}
    {A T η : ℝ} {B m : K → ℝ} {i : Fin 3} {k : ℤ}

private theorem twin_disjoint (h : Ordered ν f A B m T η) (ha : Across ν i k f A B)
    (j l : K) (hne : j ≠ l) (x : Site) (hx : twin i k f j x ≠ 0) :
    twin i k f l x = 0 := by
  rw [twin_apply]
  rcases (twin_ne_iff h.pos i k j x).mp hx with hx|hx
  · have hz := ha.disjoint j l _ hx
    rw [show axisReflection i k (axisReflection i k x) = x by simp [axisReflection]] at hz
    rw [h.disjoint j l hne _ hx,hz,add_zero]
  · rw [ha.disjoint j l _ hx,h.disjoint j l hne _ hx,add_zero]

private theorem twin_apart (h : Ordered ν f A B m T η) (hν : IsFreeBoundaryState betaChi ν)
    (ha : Across ν i k f A B) (j l : K) (hne : j ≠ l) (x y : Site)
    (hx : twin i k f j x ≠ 0) (hy : twin i k f l y ≠ 0) : edge ν x y ≤ A * B l / 4 := by
  rcases (twin_ne_iff h.pos i k j x).mp hx with hx|hx <;>
    rcases (twin_ne_iff h.pos i k l y).mp hy with hy|hy
  · rw [← edge_mirror hν i k x y]
    exact h.apart j l hne _ _ hx hy
  · have he := ha.apart j l _ _ hx hy
    rw [show axisReflection i k (axisReflection i k x) = x by simp [axisReflection]] at he
    exact he
  · rw [← edge_mirror hν i k x y]
    exact ha.apart j l _ _ hx hy
  · exact h.apart j l hne _ _ hx hy

theorem twin_ordered (h : Ordered ν f A B m T η) (hν : IsFreeBoundaryState betaChi ν)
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
  total := h.twin_sum hν ha
  row := h.twin_row hν ha
  disjoint := h.twin_disjoint ha
  apart := h.twin_apart hν ha
  order := h.order

theorem twin_abs_ordered (h : Ordered ν |f| A B m T η) (hν : IsFreeBoundaryState betaChi ν)
    (ha : Across ν i k f A B) (hf : Signed f) (hm : ∀ j, m j ≤ 1/16)
    (ht : η * (2*T) * Real.exp (8*(2*T)) ≤ 1/4) :
    Ordered ν |twin i k f| A B (twice m) (2*T) η := by
  rw [twin_abs i k hf]
  exact h.twin_ordered hν ha.abs hm ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Ordered
