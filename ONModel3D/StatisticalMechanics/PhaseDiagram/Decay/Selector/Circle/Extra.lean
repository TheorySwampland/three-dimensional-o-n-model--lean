module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Site

/-! One auxiliary label of the direction `e i` in the boundary state: its square is bounded by
a constant and a double label, and it can be dropped. This serves an odd number of marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open Filter MeasureTheory Set Function
open scoped Topology
open Tensor (corner)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}
  {f : Fin n → Fin N → ℝ} {g : Fin N → ℝ} {o v : Fin n} {c : ℝ}

/-- The sites other than `o`. -/
abbrev others (o : Fin n) : Finset (Fin n) := Finset.univ.erase o

/-- The square of the auxiliary label. -/
theorem read_square (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1) (h0 : f o = 0)
    (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1) (hc : 0 < c) (hcf : ∀ k, c ≤ skew i g (f k))
    (x : Fin n → Site) (hv : v ≠ o) :
    (read ν (fun k => null i (f k)) x Finset.univ {o, v}).re ≤
      (read ν (fun k => null i (f k)) x (others o) {v}).re + (c ^ 2)⁻¹ *
        (read ν (fun k => null i (update f o g k)) x Finset.univ {o, v}).re := by
  have hov : o ∉ ({v} : Finset (Fin n)) := by simpa using hv.symm
  refine le_of_tendsto_of_tendsto (tendsto_pack h hij f x Finset.univ {o, v})
    ((tendsto_pack h hij f x (others o) {v}).add
      ((tendsto_pack h hij (update f o g) x Finset.univ {o, v}).const_mul _))
    (.of_forall fun k => ?_)
  let X (l : Fin n) : DyadicTorus k := dyadicProjection k (x l)
  have hp (f : Fin n → Fin N → ℝ) (s D : Finset (Fin n)) : tour_pack h i j k f x s D =
      (mom Prod.fst (torusTarget (dyadicProjection k)) (fun _ => β)
        (legs (fun k => null i (f k)) X s * legs (fun k => null i (f k)) X D) 1).re := by
    rw [mom_pack hij (strength h k) fun k l => null_dot i (f k) (f l), Complex.ofReal_re]
    rfl
  have hs := square_le (κ := Fin n ×ₗ Bool) (u := Prod.fst)
    (v := torusTarget (dyadicProjection k)) hij (strength h k)
    (f := fun q => f (ofLex q).1) (fun q => hf _) hg hc (fun q => hcf _)
    (fun q => X (ofLex q).1) (seats (others o) {v}) (X o)
  have hl : legs (fun q : Fin n ×ₗ Bool => null i (f (ofLex q).1)) (fun q => X (ofLex q).1)
      (seats (others o) {v}) = legs (fun k => null i (f k)) X (others o) *
        legs (fun k => null i (f k)) X {v} := prod_seats _ _ fun k => leg (null i (f k)) (X k)
  have hw (e : Fin N → ℝ) : leg (null i e) (X o) * (leg (null i e) (X o) *
      (legs (fun k => null i (f k)) X (others o) * legs (fun k => null i (f k)) X {v})) =
        legs (fun k => null i (update f o e k)) X Finset.univ *
          legs (fun k => null i (update f o e k)) X {o, v} := by
    have e1 : legs (fun k => null i (update f o e k)) X Finset.univ =
        leg (null i e) (X o) * legs (fun k => null i (f k)) X (others o) := by
      rw [legs, ← Finset.mul_prod_erase _ _ (Finset.mem_univ o), update_self]
      exact congrArg _ (Finset.prod_congr rfl fun l hl => by
        rw [update_of_ne (Finset.ne_of_mem_erase hl)])
    have e2 : legs (fun k => null i (update f o e k)) X {o, v} =
        leg (null i e) (X o) * legs (fun k => null i (f k)) X {v} := by
      rw [legs, Finset.prod_insert hov, update_self, Finset.prod_singleton, update_of_ne hv, legs,
        Finset.prod_singleton]
    rw [e1, e2]
    ring
  rw [hl, hw, hw, ← h0, update_eq_self] at hs
  beta_reduce
  rw [hp, hp, hp]
  exact hs

/-- The auxiliary label is dropped. -/
theorem read_drop (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1) (h0 : f o = 0) (x : Fin n → Site) :
    (read ν (fun k => null i (f k)) x (others o) (others o)).re ≤
      N * (read ν (fun k => null i (f k)) x Finset.univ Finset.univ).re := by
  refine le_of_tendsto_of_tendsto (tendsto_pack h hij f x (others o) (others o))
    ((tendsto_pack h hij f x Finset.univ Finset.univ).const_mul _) (.of_forall fun k => ?_)
  have hp (s : Finset (Fin n)) : tour_pack h i j k f x s s =
      (mom Prod.fst (torusTarget (dyadicProjection k)) (fun _ => β)
        (pairs (fun k => null i (f k)) (fun l => dyadicProjection k (x l)) s) 1).re := by
    have h2 : legs (fun k => null i (f k)) (fun l => dyadicProjection k (x l)) s *
        legs (fun k => null i (f k)) (fun l => dyadicProjection k (x l)) s =
          pairs (fun k => null i (f k)) (fun l => dyadicProjection k (x l)) s := by
      simp only [legs, pairs, sq, Finset.prod_mul_distrib]
    rw [← h2, mom_pack hij (strength h k) fun k l => null_dot i (f k) (f l), Complex.ofReal_re]
    rfl
  have h3 := pairs_drop (u := Prod.fst) (v := torusTarget (dyadicProjection k)) hij (strength h k)
    hf (fun l => dyadicProjection k (x l)) (Finset.notMem_erase o Finset.univ) h0
  rw [Finset.insert_erase (Finset.mem_univ o)] at h3
  beta_reduce
  rw [hp, hp]
  exact h3

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
