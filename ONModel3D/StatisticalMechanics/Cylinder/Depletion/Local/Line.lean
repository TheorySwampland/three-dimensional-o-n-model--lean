module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Definition
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Distance
import Mathlib.Tactic.Linarith

/-! A finite free correlation can be paid for by a straight line inside
the region. At each endpoint a single amplitude cost remains available
for the two extra factors of the field path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local

open PhaseDiagram Stiffness Stem

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

variable {β : ℝ} {a : Site → ℝ} {x : Site} {Λ : Finset Site}

theorem freeBox_step (hβ : 0 < β) (ha : IsInner a) (k : Fin 3)
    (hx : x ∈ Λ) (hy : x + Pi.single k 1 ∈ Λ) :
    a x * a (x + Pi.single k 1) * Real.tanh β ≤ freeBox β Λ a x (x + Pi.single k 1) := by
  refine (Color.mul_tanh_le hβ.le ⟨mul_nonneg (ha.nonneg _) (ha.nonneg _),
    (mul_le_of_le_one_right (ha.nonneg _) (ha _).2).trans (ha _).2⟩).trans ?_
  have hs (l : Fin 3) : x + Pi.single l 1 = x + Pi.single k 1 ↔ l = k := by
    constructor
    · intro h
      have h' := congrFun (add_left_cancel h) l
      by_contra hn
      simp [hn] at h'
    · rintro rfl
      rfl
  have hne : x ≠ x + Pi.single k 1 := by
    intro h
    have := congrFun h k
    simp at this
  rw [freeBox_in β a hx hy]
  have h := tanh_le_correlation (pairs_bond_nonneg hβ.le ha.nonneg Λ)
    (i := ⟨x, hx⟩) (j := ⟨_, hy⟩) fun h => hne (congrArg Subtype.val h)
  rw [pairs_apply] at h
  simp only [hs, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact h

theorem freeBox_line (hβ : 0 < β) (ha : IsInner a) (k : Fin 3) (d : ℕ)
    (hΛ : ∀ i : ℕ, i ≤ d → x + Pi.single k (i:ℤ) ∈ Λ) :
    0 < freeBox β Λ a x (x + Pi.single k (d:ℤ)) ∧
      -Real.log (freeBox β Λ a x (x + Pi.single k (d:ℤ))) +
        toll a x + toll a (x + Pi.single k (d:ℤ)) ≤ bondCost β * d + 2 * Stem.segment a x k d := by
  have hx : x ∈ Λ := by simpa using hΛ 0 (Nat.zero_le _)
  induction d with
  | zero =>
    have he : freeBox β Λ a x x = 1 := by
      rw [freeBox_in β a hx hx, correlation]
      simp only [sgn_sq, average_const]
    simp only [Stem.segment, Nat.cast_zero, Pi.single_zero, add_zero, he, Real.log_one, neg_zero,
      zero_add, mul_zero, Finset.sum_range_one, two_mul]
    exact ⟨one_pos, le_rfl⟩
  | succ d ih =>
    obtain ⟨hpos,hline⟩ := ih fun i hi => hΛ i (Nat.le_succ_of_le hi)
    have hy := hΛ d (Nat.le_succ _)
    have hz := hΛ (d+1) le_rfl
    rw [line_succ] at hz
    let y := x + Pi.single k (d:ℤ)
    let z := y + Pi.single k 1
    have hmul : freeBox β Λ a x y * freeBox β Λ a y z ≤ freeBox β Λ a x z := by
      rw [freeBox_in β a hx hy, freeBox_in β a hy hz, freeBox_in β a hx hz]
      exact correlation_mul_le (pairs_bond_nonneg hβ.le ha.nonneg Λ) _ _ _
    have h := (mul_le_mul_of_nonneg_left (freeBox_step hβ ha k hy hz) hpos.le).trans hmul
    have h₀ := mul_pos (mul_pos (ha y).1 (ha z).1) (tanh_pos hβ)
    have hlog := Real.log_le_log (mul_pos hpos h₀) h
    rw [Real.log_mul hpos.ne' h₀.ne', Real.log_mul (mul_pos (ha y).1 (ha z).1).ne'
      (tanh_pos hβ).ne', Real.log_mul (ha y).1.ne' (ha z).1.ne'] at hlog
    rw [segment_succ, line_succ]
    refine ⟨(mul_pos hpos h₀).trans_le h, ?_⟩
    push_cast
    unfold toll bondCost at *
    dsimp only [z,y] at hlog
    linarith only [hlog, hline]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local
end
