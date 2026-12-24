module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Variation

/-! The conditional circle system keeps the local bounds at the sites where
the radii nearby are at least one half,
uniform-phase-diagram/arm/lift.md, lines 58–66. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift

open LeeYang PhaseDiagram
open Plane (radius radius_nonneg radius_le_one split magnet)

variable {I E : Type} [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {S : Finset I} {d : ℕ} {k K : ℝ}

/-- The sites of the set where all radii nearby are at least one half. -/
def wide (a b : Fin N) (u v : E → I) (J : E → ℝ) (S : Finset I) (σ : I → Spin N) : Finset I := by
  classical exact S.filter fun i => ∀ j, Near u v J i j → 1 / 2 ≤ radius a b (σ j)

omit [Fintype E] in
theorem mem_wide {σ : I → Spin N} {i : I} : i ∈ wide a b u v J S σ ↔
    i ∈ S ∧ ∀ j, Near u v J i j → 1 / 2 ≤ radius a b (σ j) := by
  simp [wide]

omit [Fintype E] in
/-- The two ends of a nonzero edge at a site are near that site. -/
theorem near_ends {i : I} {e : E} (he : J e ≠ 0) (hi : u e = i ∨ v e = i) :
    Near u v J i (u e) ∧ Near u v J i (v e) := by
  rcases hi with hi | hi
  · exact ⟨Or.inl hi, Or.inr ⟨e, he, Or.inl ⟨hi, rfl⟩⟩⟩
  · exact ⟨Or.inr ⟨e, he, Or.inr ⟨rfl, hi⟩⟩, Or.inl hi⟩

/-- The conditional couplings and fields satisfy the local bounds. -/
theorem Local.restrict (hl : Local u v J h S d k K) (σ : I → Spin N) :
    Local u v (fun e => J e * (radius a b (σ (u e)) * radius a b (σ (v e))))
      (fun i => h i * radius a b (σ i)) (wide a b u v J S σ) d (k / 4) K := by
  have hr (i j : I) : 0 ≤ radius a b (σ i) * radius a b (σ j) :=
    mul_nonneg (radius_nonneg _) (radius_nonneg _)
  have hr1 (i j : I) : radius a b (σ i) * radius a b (σ j) ≤ 1 :=
    (mul_le_of_le_one_right (radius_nonneg _) (radius_le_one _)).trans (radius_le_one _)
  have hn {i j : I} (hij : Near u v (fun e => J e * (radius a b (σ (u e)) *
      radius a b (σ (v e)))) i j) : Near u v J i j := by
    rcases hij with hij | ⟨e, he, hij⟩
    · exact Or.inl hij
    · exact Or.inr ⟨e, left_ne_zero_of_mul he, hij⟩
  have hs (j : I) : star u v (fun e => J e * (radius a b (σ (u e)) *
      radius a b (σ (v e)))) j ⊆ star u v J j := fun e he => by
    rw [mem_star] at he ⊢
    exact ⟨left_ne_zero_of_mul he.1, he.2⟩
  constructor
  · exact fun e => mul_nonneg (hl.coupling_nonneg e) (hr _ _)
  · exact fun i => mul_nonneg (hl.field_nonneg i) (radius_nonneg _)
  · exact fun e he hS => hl.independent e (left_ne_zero_of_mul he)
      ⟨(mem_wide.mp hS.1).1, (mem_wide.mp hS.2).1⟩
  · intro e he hS
    have hJ := left_ne_zero_of_mul he
    have h1 : k ≤ J e := hl.lower e hJ (hS.imp (fun h => (mem_wide.mp h).1)
      fun h => (mem_wide.mp h).1)
    have h2 : 1 / 2 ≤ radius a b (σ (u e)) ∧ 1 / 2 ≤ radius a b (σ (v e)) := by
      rcases hS with hS | hS
      · have := near_ends (u := u) (v := v) hJ (Or.inl rfl : u e = u e ∨ v e = u e)
        exact ⟨(mem_wide.mp hS).2 _ this.1, (mem_wide.mp hS).2 _ this.2⟩
      · have := near_ends (u := u) (v := v) hJ (Or.inr rfl : u e = v e ∨ v e = v e)
        exact ⟨(mem_wide.mp hS).2 _ this.1, (mem_wide.mp hS).2 _ this.2⟩
    calc k / 4 = k * (1 / 2 * (1 / 2)) := by ring
      _ ≤ _ := mul_le_mul h1 (mul_le_mul h2.1 h2.2 (by norm_num) (radius_nonneg _))
        (by norm_num) (hl.coupling_nonneg e)
  · exact fun i hi j hj => (Finset.card_le_card (hs j)).trans
      (hl.degree i (mem_wide.mp hi).1 j (hn hj))
  · exact fun i hi j hj e he => (mul_le_of_le_one_right (hl.coupling_nonneg e) (hr1 _ _)).trans
      (hl.upper i (mem_wide.mp hi).1 j (hn hj) e (hs j he))
  · exact fun i hi j hj => (mul_le_of_le_one_right (hl.field_nonneg j) (radius_le_one _)).trans
      (hl.field i (mem_wide.mp hi).1 j (hn hj))

variable [Fintype I]

/-- The circle bound for the conditional system. -/
theorem gap_ge {c : ℝ} (hl : Local u v J h S d k K)
    (hc : ∀ (A : E → ℝ) (g : I → ℝ) (T : Finset I), Local u v A g T d (k / 4) K → ∀ x : I → ℝ,
      c * ∑ i ∈ T, circleMean u v A g (fun z => XY.re (z i * z i)) * x i ^ 2 ≤
        (∑ i, x i * circleMean u v A g fun z => XY.re (z i)) ^ 2 -
          ∑ i, ∑ j, x i * x j * circleMean u v A g fun z => XY.re (z i * z j))
    (σ : I → Spin N) (x : I → ℝ) :
    c * ∑ i ∈ wide a b u v J S σ, split a b u v J h σ i i * x i ^ 2 ≤ gap a b u v J h σ x := by
  have h := hc _ _ _ (hl.restrict (a := a) (b := b) σ) fun i => x i * radius a b (σ i)
  refine (le_of_eq ?_).trans (h.trans_eq ?_)
  · refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    change radius a b (σ i) * radius a b (σ i) * circleMean u v _ _ _ * _ = _
    ring
  · refine congrArg₂ (· - ·) (congrArg (· ^ 2) (Finset.sum_congr rfl fun i _ => ?_))
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    · change _ = x i * (radius a b (σ i) * circleMean u v _ _ _)
      ring
    · change _ = x i * x j * (radius a b (σ i) * radius a b (σ j) * circleMean u v _ _ _)
      ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift
end
