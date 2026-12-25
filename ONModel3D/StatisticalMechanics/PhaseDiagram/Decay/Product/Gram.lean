module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Passage
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Basic

/-! The entrywise product of the two-point function and of the one-visit matrix
is positive semidefinite for a boundary state with at most four components,
non-gaussianity/reconnect/product.md, (1), with its Cauchy inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product

open Filter MeasureTheory
open scoped Topology ComplexConjugate
open Threshold (BoundaryState)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem value_single {I : Type} [Fintype I] [DecidableEq I] (i j : Fin N) (x : I)
    (η : I → Spin N) : value i j (Pi.single x 1) η = coord i j (η x) := by
  rw [value, Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [Pi.single_eq_of_ne hy]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The kernel `G x y * H x y` with the double label at `o`. -/
def gram (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (o x y : Site) : ℝ :=
  Growth.table i j ν {x} {y} * Growth.triple i j ν o x y

theorem gram_finite {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (hij : i ≠ j)
    (hN : N.val ≤ 4) (u v : E → I) {J : E → ℝ} (hJ : 0 ≤ J) (o : I) {S : Finset Site}
    (π : Site → I) (f : Site → ℝ) :
    0 ≤ ∑ a ∈ S, ∑ b ∈ S, f a * f b *
      (table u v J i j {Pi.single (π a) 1} {Pi.single (π b) 1} *
        table u v J i j {Pi.single o 1, Pi.single o 1}
          {Pi.single (π a) 1, Pi.single (π b) 1}) := by
  classical
  have h := Square.square_nonneg hij hN u v hJ o fun t => ∑ a ∈ S, if π a = t then f a else 0
  have he (s t : I) : table u v J i j {Pi.single s 1} {Pi.single t 1} *
      table u v J i j {Pi.single o 1, Pi.single o 1} {Pi.single s 1, Pi.single t 1} =
      LeeYang.mean (LayerBridge.Capacity.exchange (N := N) u v J)
        (fun σ => (coord i j (σ s) * conj (coord i j (σ t))).re) *
      LeeYang.mean (LayerBridge.Capacity.exchange (N := N) u v J) (fun σ =>
        (coord i j (σ o) ^ 2 * conj (coord i j (σ s)) * conj (coord i j (σ t))).re) := by
    simp only [table, labels, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, value_single, sq, mul_assoc]
  simp only [← he] at h
  refine h.trans_eq ?_
  simp only [Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
  simp only [Finset.sum_comm (s := Finset.univ) (t := S), Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  exact Finset.sum_comm

/-- Positive semidefiniteness in infinite volume, product.md (1). -/
theorem gram_nonneg (hij : i ≠ j) (hN : N.val ≤ 4) (h : BoundaryState β ν) (o : Site)
    (S : Finset Site) (f : Site → ℝ) :
    0 ≤ ∑ a ∈ S, ∑ b ∈ S, f a * f b * gram i j ν o a b := by
  refine ge_of_tendsto (tendsto_finsetSum S fun a _ => tendsto_finsetSum S fun b _ =>
    ((table_passage h i j {a} {b}).mul (table_passage h i j {o, o} {a, b})).const_mul (f a * f b))
    (Eventually.of_forall fun k => ?_)
  exact gram_finite hij hN Prod.fst (torusTarget (dyadicProjection k)) (fun _ => h.pos.le)
    (dyadicProjection k o) (dyadicProjection k) f

/-- The Cauchy inequality of a positive semidefinite kernel. -/
theorem gram_cauchy (hij : i ≠ j) (hN : N.val ≤ 4) (h : BoundaryState β ν) (o : Site)
    (S : Finset Site) (f g : Site → ℝ) :
    (∑ a ∈ S, ∑ b ∈ S, f a * g b * gram i j ν o a b) ^ 2 ≤
      (∑ a ∈ S, ∑ b ∈ S, f a * f b * gram i j ν o a b) *
        ∑ a ∈ S, ∑ b ∈ S, g a * g b * gram i j ν o a b := by
  have hs (a b : Site) : gram i j ν o a b = gram i j ν o b a := by
    rw [gram, gram, Growth.table_flip i j ν {a}, Growth.triple, Growth.triple,
      Multiset.pair_comm a b]
  have hc : ∑ a ∈ S, ∑ b ∈ S, g a * f b * gram i j ν o a b =
      ∑ a ∈ S, ∑ b ∈ S, f a * g b * gram i j ν o a b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [hs b a, mul_comm (g b)]
  have hd := discrim_le_zero (a := ∑ a ∈ S, ∑ b ∈ S, f a * f b * gram i j ν o a b)
    (b := 2 * ∑ a ∈ S, ∑ b ∈ S, f a * g b * gram i j ν o a b)
    (c := ∑ a ∈ S, ∑ b ∈ S, g a * g b * gram i j ν o a b) fun x => by
    refine (gram_nonneg hij hN h o S fun a => x * f a + g a).trans_eq ?_
    have he (a b : Site) : (x * f a + g a) * (x * f b + g b) * gram i j ν o a b =
        x * x * (f a * f b * gram i j ν o a b) + x * (f a * g b * gram i j ν o a b) +
          x * (g a * f b * gram i j ν o a b) + g a * g b * gram i j ν o a b := by ring
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hc]
    ring
  rw [discrim] at hd
  linarith only [hd]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product
end
