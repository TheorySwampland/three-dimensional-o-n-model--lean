module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Matched

/-! Bonds of a finite graph with bounded degrees fall into a bounded number of
matchings, and the variance of every weighted sum of bonds in a homogeneous
field is bounded, uniform-phase-diagram/arm/thermal.md, equation (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] {N : ℕ+}
  {u v : E → I}

/-- Two different edges with a common end. -/
def Touch (u v : E → I) (e f : E) : Prop :=
  e ≠ f ∧ (u e = u f ∨ u e = v f ∨ v e = u f ∨ v e = v f)

omit [Fintype I] [DecidableEq I] in
/-- Edges can be colored with twice the degree plus one colors. -/
theorem exists_coloring {Δ : ℕ}
    (hd : ∀ i, ∀ s : Finset E, (∀ e ∈ s, u e = i ∨ v e = i) → s.card ≤ Δ) :
    ∃ c : E → Fin (2 * Δ + 1), ∀ e f, Touch u v e f → c e ≠ c f := by
  classical
  have h (s : Finset E) : ∃ c : E → Fin (2 * Δ + 1), ∀ e ∈ s, ∀ f ∈ s, Touch u v e f → c e ≠ c f := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | insert e s he ih =>
      obtain ⟨c, hc⟩ := ih
      let t := s.filter fun f => Touch u v e f
      have ht : t.card ≤ 2 * Δ := by
        have h1 : t ⊆ (Finset.univ.filter fun f => u f = u e ∨ v f = u e) ∪
            (Finset.univ.filter fun f => u f = v e ∨ v f = v e) := by
          intro f hf
          have h2 := (Finset.mem_filter.mp hf).2.2
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases h2 with h2 | h2 | h2 | h2 <;> simp [h2]
        have h2 := hd (u e) (Finset.univ.filter fun f => u f = u e ∨ v f = u e) fun f hf =>
          (Finset.mem_filter.mp hf).2
        have h3 := hd (v e) (Finset.univ.filter fun f => u f = v e ∨ v f = v e) fun f hf =>
          (Finset.mem_filter.mp hf).2
        have h4 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
        omega
      obtain ⟨m, hm⟩ : ∃ m, m ∉ t.image c := by
        by_contra hn
        push Not at hn
        have h1 : (Finset.univ : Finset (Fin (2 * Δ + 1))) ⊆ t.image c := fun m _ => hn m
        have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
        rw [Finset.card_univ, Fintype.card_fin] at h2
        omega
      refine ⟨Function.update c e m, ?_⟩
      have hne (f : E) (hf : f ∈ s) (hef : Touch u v e f) : m ≠ c f := fun h =>
        hm (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hef⟩, h.symm⟩)
      have hsym {e f : E} (h : Touch u v e f) : Touch u v f e := by
        refine ⟨h.1.symm, ?_⟩
        rcases h.2 with h | h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr (Or.inl h.symm))
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr (Or.inr h.symm))
      intro f hf g hg hfg
      rcases Finset.mem_insert.mp hf with rfl | hf' <;> rcases Finset.mem_insert.mp hg with rfl | hg'
      · exact (hfg.1 rfl).elim
      · rw [Function.update_self, Function.update_of_ne hfg.1.symm]
        exact hne g hg' hfg
      · rw [Function.update_self, Function.update_of_ne hfg.1]
        exact (hne f hf' (hsym hfg)).symm
      · have h1 : f ≠ e ∧ g ≠ e := by
          constructor <;> rintro rfl <;> exact he ‹_›
        rw [Function.update_of_ne h1.1, Function.update_of_ne h1.2]
        exact hc f hf' g hg' hfg
  obtain ⟨c, hc⟩ := h Finset.univ
  exact ⟨c, fun e f => hc e (Finset.mem_univ e) f (Finset.mem_univ f)⟩

/-- The variance of a weighted sum of bonds on a finite graph with bounded degrees. The
constant depends only on the number of components, the degree and the range of couplings. -/
theorem exists_bond_variance (hN : 2 ≤ (N : ℕ)) (hS : Lift.SpinBound N) (Δ : ℕ) {b₀ b₁ : ℝ}
    (hb : 0 < b₀) : ∃ C : ℝ, 0 < C ∧ ∀ (I E : Type) [Fintype I] [Fintype E] (u v : E → I)
      (J : E → ℝ) (h : ℝ), (∀ i, ∀ s : Finset E, (∀ e ∈ s, u e = i ∨ v e = i) → s.card ≤ Δ) →
      (∀ e, b₀ ≤ J e) → (∀ e, J e ≤ b₁) → 0 < h → h ≤ 1 → ∀ (a : Fin N) (b : E → ℝ),
      covariance (Plane.energy a u v J (fun _ => h) 0)
        (fun s : I → Spin N => ∑ e, b e * ⟪(s (u e)).val, (s (v e)).val⟫_ℝ)
        (fun s => ∑ e, b e * ⟪(s (u e)).val, (s (v e)).val⟫_ℝ) ≤
          C * h ^ (-(2 / 3) : ℝ) * ∑ e, b e ^ 2 := by
  obtain ⟨C, hC, hv⟩ := exists_matching_variance (b₁ := b₁) hN hS Δ hb
  refine ⟨(2 * Δ + 1 : ℕ) * C, by positivity, ?_⟩
  intro I E _ _ u v J h hd h0 h1 hh hh1 a b
  classical
  obtain ⟨c, hc⟩ := exists_coloring hd
  let H := Plane.energy a u v J (fun _ => h) (0 : (I → Spin N) → ℝ)
  have hH : Continuous H := Plane.continuous_energy continuous_const
  let S (m : Fin (2 * Δ + 1)) : Finset E := Finset.univ.filter fun e => c e = m ∧ u e ≠ v e
  have hS' (m : Fin (2 * Δ + 1)) : Matching u v (S m) := by
    refine ⟨fun e he => (Finset.mem_filter.mp he).2.2, fun e he f hf h2 => ?_⟩
    by_contra hef
    refine hc e f ⟨hef, ?_⟩ ((Finset.mem_filter.mp he).2.1.trans (Finset.mem_filter.mp hf).2.1.symm)
    rcases h2 with h2 | h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr h2))
  let A (m : Fin (2 * Δ + 1)) (s : I → Spin N) : ℝ :=
    ∑ p : {e // e ∈ S m}, b p * ⟪(s (u p)).val, (s (v p)).val⟫_ℝ
  have hA (m : Fin (2 * Δ + 1)) : Continuous (A m) := continuous_finsetSum _ fun p _ =>
    continuous_const.mul (continuous_bond (u := u) (v := v) (p : E))
  have hsub (m : Fin (2 * Δ + 1)) (f : E → ℝ) : ∑ p : {e // e ∈ S m}, f p =
      ∑ e, if c e = m ∧ u e ≠ v e then f e else 0 := by
    rw [Finset.sum_coe_sort (S m) f, Finset.sum_filter]
  have hcol (f : E → ℝ) : ∑ m, ∑ p : {e // e ∈ S m}, f p = ∑ e, if u e ≠ v e then f e else 0 := by
    simp only [hsub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : u e ≠ v e
    · simp [he]
    · simp [he]
  let r : ℝ := ∑ e, if u e ≠ v e then 0 else b e
  have he (s : I → Spin N) : ∑ e, b e * ⟪(s (u e)).val, (s (v e)).val⟫_ℝ = ∑ m, A m s + r := by
    rw [hcol fun e => b e * ⟪(s (u e)).val, (s (v e)).val⟫_ℝ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : u e = v e
    · rw [ite_eq_right (not_not.mpr he), ite_eq_right (not_not.mpr he), he,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one, zero_add]
    · rw [ite_eq_left he, ite_eq_left he, add_zero]
  simp only [he]
  have hs := variance_add_const (F := fun s => ∑ m, A m s) hH
    (continuous_finsetSum _ fun m _ => hA m) r
  refine hs.le.trans ((variance_sum_le hH Finset.univ fun m _ => hA m).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun m _ => hv I E u v J h hd h0 h1 hh hh1 a (S m) (hS' m) b).trans ?_
  rw [← Finset.mul_sum, hcol fun e => b e ^ 2, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_)
    (Real.rpow_nonneg hh.le _)) hC.le
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
