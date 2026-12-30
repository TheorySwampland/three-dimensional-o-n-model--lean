module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Table
public import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.Combinatorics.Pigeonhole

/-! Each magnetic point charges one neighbor or the fixed sources.
After choosing the neighbors, remove a vertex with at most one
incoming edge. A two-factor integral suffices even on a cycle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

variable {n : ℕ}

structure Prices (μ : Measure (Point 2)) (C : ℝ≥0∞) where
  one : Point 2 → ℝ≥0∞
  pair : Point 2 → Point 2 → ℝ≥0∞
  one_ge : ∀ x, 1 ≤ one x
  pair_ge : ∀ x y, 1 ≤ pair x y
  symmetric : ∀ x y, pair x y = pair y x
  measurable_one : Measurable one
  measurable_pair : Measurable (Function.uncurry pair)
  square_one : (∫⁻ y, (one y)^2 ∂μ) ≤ C
  square_pair : ∀ x, (∫⁻ y, (pair x y)^2 ∂μ) ≤ C

def remove (f : Fin n → Fin n) (i j : Fin n) := if f j = i then j else f j

namespace Prices

variable {μ : Measure (Point 2)} {C : ℝ≥0∞} (P : Prices μ C)

def edge (f : Fin n → Fin n) (x : Config 2 n) (j : Fin n) :=
  if f j = j then P.one (x j) else P.pair (x j) (x (f j))

def graph (s : Finset (Fin n)) (f : Fin n → Fin n) (x : Config 2 n) :=
  ∏ j ∈ s, P.edge f x j

theorem graph_measurable (s : Finset (Fin n)) (f : Fin n → Fin n) :
    Measurable (P.graph s f) := by
  refine Finset.measurable_prod _ fun j _ => ?_
  by_cases hj : f j = j
  · simp only [edge, ite_eq_left hj]
    exact P.measurable_one.comp (measurable_pi_apply _)
  simp only [edge, ite_eq_right hj]
  have hm : Measurable (fun x : Config 2 n => (x j, x (f j))) :=
    (measurable_pi_apply j).prodMk (measurable_pi_apply (f j))
  exact P.measurable_pair.comp (f := fun x : Config 2 n => (x j, x (f j))) hm

def incoming (s : Finset (Fin n)) (f : Fin n → Fin n) (i : Fin n) :=
  (s.erase i).filter (fun j => f j = i)

def back (s : Finset (Fin n)) (f : Fin n → Fin n) (i : Fin n) (x : Config 2 n) (y : Point 2) :=
  ∏ j ∈ incoming s f i, P.pair (x j) y

theorem graph_update (s : Finset (Fin n)) (f : Fin n → Fin n) (x : Config 2 n)
    {i : Fin n} (hi : i ∈ s) (y : Point 2) :
    P.graph s f (Function.update x i y) ≤
      P.edge f (Function.update x i y) i * P.back s f i x y * P.graph (s.erase i) (remove f i) x := by
  rw [graph, ← Finset.mul_prod_erase _ _ hi, mul_assoc, back, incoming, Finset.prod_filter,
    graph, ← Finset.prod_mul_distrib]
  refine mul_le_mul_right (Finset.prod_le_prod fun j hj => ?_) _
  have hji := (Finset.mem_erase.mp hj).1
  by_cases he : f j = i
  · have hn : f j ≠ j := he.trans_ne (Ne.symm hji)
    simp only [edge, remove, ite_eq_left he, ite_eq_right hn,
      Function.update_of_ne hji]
    rw [he, Function.update_self]
    exact le_mul_of_one_le_right' (P.one_ge _)
  simp only [edge, remove, ite_eq_right he, one_mul,
    Function.update_of_ne hji, Function.update_of_ne he, le_refl]

end Prices


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
