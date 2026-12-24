module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Force
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Linear

/-! Replacing the edges of a matching by new spins, and the variance of a weighted
sum of these edges, uniform-phase-diagram/arm/thermal.md, lines 1–60, and
uniform-phase-diagram/arm/radial.md, lines 145–160. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection
open scoped InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] {N : ℕ+}
  {u v : E → I} {J : E → ℝ} {h κ : ℝ} {S : Finset E}

/-- Edges which pairwise have no common end. -/
def Matching (u v : E → I) (S : Finset E) : Prop :=
  (∀ e ∈ S, u e ≠ v e) ∧ ∀ e ∈ S, ∀ f ∈ S, (u e = u f ∨ u e = v f ∨ v e = v f) → e = f

/-- The number of ends of an edge at a site. -/
def ends (u v : E → I) (e : E) (i : I) : ℝ := (if u e = i then 1 else 0) + if v e = i then 1 else 0

omit [Fintype I] [Fintype E] [DecidableEq E] in
theorem ends_nonneg (e : E) (i : I) : 0 ≤ ends u v e i := by
  unfold ends
  positivity

omit [Fintype E] [DecidableEq E] in
theorem sum_ends (e : E) (f : I → ℝ) : ∑ i, ends u v e i * f i = f (u e) + f (v e) := by
  simp only [ends, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

omit [Fintype I] [Fintype E] [DecidableEq E] in
/-- At most one end of a matching lies at a site. -/
theorem Matching.sum_ends_le (hS : Matching u v S) (i : I) :
    ∑ p : {e // e ∈ S}, ends u v p i ≤ 1 := by
  by_cases hp : ∃ p : {e // e ∈ S}, ends u v p i ≠ 0
  · obtain ⟨p, hp⟩ := hp
    have hpi : u p = i ∨ v p = i := by
      by_contra hn
      push Not at hn
      exact hp (by simp [ends, hn.1, hn.2])
    rw [Finset.sum_eq_single p]
    · have hl := hS.1 p p.property
      rcases hpi with h1 | h1
      · have h2 : v p ≠ i := fun h2 => hl (h1.trans h2.symm)
        simp [ends, h1, h2]
      · have h2 : u p ≠ i := fun h2 => hl (h2.trans h1.symm)
        simp [ends, h1, h2]
    · intro q _ hq
      by_contra hn
      have hqi : u q = i ∨ v q = i := by
        by_contra hm
        push Not at hm
        exact hn (by simp [ends, hm.1, hm.2])
      refine hq (Subtype.ext ?_)
      rcases hpi with h1 | h1 <;> rcases hqi with h2 | h2
      · exact hS.2 q q.property p p.property (Or.inl (h2.trans h1.symm))
      · exact (hS.2 p p.property q q.property (Or.inr (Or.inl (h1.trans h2.symm)))).symm
      · exact hS.2 q q.property p p.property (Or.inr (Or.inl (h2.trans h1.symm)))
      · exact hS.2 q q.property p p.property (Or.inr (Or.inr (h2.trans h1.symm)))
    · exact fun h => (h (Finset.mem_univ p)).elim
  · push Not at hp
    rw [Finset.sum_eq_zero fun p _ => hp p]
    exact zero_le_one

/-- The frame in which the edges of a matching carry new spins. -/
def pieceFrame (u v : E → I) (J : E → ℝ) (h κ : ℝ) (S : Finset E) :
    Frame I {e // ¬e ∈ S} {e // e ∈ S} where
  source e := u e
  target e := v e
  coupling e := J e
  field i := h - κ * ∑ p : {e // e ∈ S}, √(J p) * ends u v p i
  left p := u p
  right p := v p
  strength p := √(J p)
  pull := κ

omit [Fintype I] [Fintype E] [DecidableEq E] in
/-- Half of the squared force on a new spin. -/
theorem pole_sq (hJ : ∀ e, 0 ≤ J e) (a : Fin N) (p : {e // e ∈ S}) (s : I → Spin N) :
    ‖(pieceFrame u v J h κ S).pole a p s‖ ^ 2 / 2 = J p * ⟪(s (u p)).val, (s (v p)).val⟫_ℝ +
      κ * (√(J p) * ((s (u p)).val a + (s (v p)).val a)) + (J p + κ ^ 2 / 2) := by
  have hq : √(J p) ^ 2 = J p := Real.sq_sqrt (hJ p)
  have h1 := sum_sq s (u p)
  have h2 := sum_sq s (v p)
  have h3 : ⟪(s (u p)).val, (s (v p)).val⟫_ℝ = ∑ k, (s (u p)).val k * (s (v p)).val k := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h4 : ‖(pieceFrame u v J h κ S).pole a p s‖ ^ 2 =
      ∑ k, (√(J p) ^ 2 * ((s (u p)).val k ^ 2 + (s (v p)).val k ^ 2 +
        2 * ((s (u p)).val k * (s (v p)).val k)) + (if k = a then 2 * √(J p) *
          ((s (u p)).val k + (s (v p)).val k) * κ + κ ^ 2 else 0)) := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    simp only [Frame.pole, pieceFrame]
    split_ifs <;> ring
  rw [h4, h3, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a, ite_eq_left (Finset.mem_univ a),
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, ← Finset.mul_sum, hq]
  ring

/-- Splitting the edges into a matching and the rest. -/
theorem sum_split (S : Finset E) (f : E → ℝ) :
    ∑ p : {e // e ∈ S}, f p + ∑ e : {e // ¬e ∈ S}, f e = ∑ e, f e := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun e => e ∈ S) f
  convert h

/-- The exponent of the old spins is the original one up to a constant. -/
theorem grown_eq (hJ : ∀ e, 0 ≤ J e) (a : Fin N) (s : I → Spin N) :
    (pieceFrame u v J h κ S).grown a s = Plane.energy a u v J (fun _ => h) 0 s +
      ∑ p : {e // e ∈ S}, (J p + κ ^ 2 / 2) := by
  have hz : ev (0 : Poly I N) = (0 : (I → Spin N) → ℝ) := funext ev_zero
  rw [Frame.grown, Frame.base, ev_act, hz]
  simp only [pole_sq hJ, Plane.energy, LayerBridge.Capacity.exchange, LeeYang.projection,
    Pi.zero_apply, add_zero, Finset.sum_add_distrib]
  have h1 := sum_split S fun e => J e * ⟪(s (u e)).val, (s (v e)).val⟫_ℝ
  have h2 : ∑ i, (pieceFrame u v J h κ S).field i * (s i).val a = ∑ i, h * (s i).val a -
      ∑ p : {e // e ∈ S}, κ * (√(J p) * ((s (u p)).val a + (s (v p)).val a)) := by
    simp only [pieceFrame, sub_mul, Finset.sum_sub_distrib]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← sum_ends (u := u) (v := v) (p : E) fun i => (s i).val a, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2]
  change ∑ e : {e // ¬e ∈ S}, J e * ⟪(s (u e)).val, (s (v e)).val⟫_ℝ + _ + _ = _
  linarith only [h1]


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
