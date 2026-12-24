module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Bound
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Transverse
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Rotation

/-! The variance of weighted squares of one visible coordinate,
uniform-phase-diagram/arm/rotation.md, lines 63–91. The common rotation of
the visible axis into the hidden axis without field trades the coordinate
for a second derivative of the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Plane (magnet split pair triple)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J : E → ℝ} {h : ℝ}

/-- Half of the weighted sum of squares of one coordinate. -/
def squares (c : Fin N) (f : I → ℝ) : Poly I N := ∑ i, C (f i / 2) * X (i, c) ^ 2

theorem squares_visible (hca : c ≠ a) (hcb : c ≠ b) (f : I → ℝ) :
    squares c f ∈ visible I a b :=
  sum_mem fun i _ => mul_mem ((visible I a b).algebraMap_mem _)
    (pow_mem (visible_X hca hcb i) 2)

theorem pderiv_squares [DecidableEq I] (f : I → ℝ) (i : I) (k : Fin N) :
    pderiv (i, k) (squares c f) = if c = k then C (f i) * X (i, c) else 0 := by
  have h1 (j : I) : pderiv (i, k) (C (f j / 2) * X (j, c) ^ 2 : Poly I N) =
      if j = i then (if c = k then C (f i) * X (i, c) else 0) else 0 := by
    rw [pderiv_C_mul, Derivation.leibniz_pow, pderiv_X_ite]
    by_cases hj : j = i
    · subst hj
      by_cases hk : c = k
      · have h2 : (C (f j) : Poly I N) = C (f j / 2) * 2 := by
          rw [show (2 : Poly I N) = C 2 from (map_ofNat C 2).symm, ← C_mul, div_mul_cancel₀ _
            two_ne_zero]
        simp only [hk, and_self, ite_true, h2]
        simp
        ring
      · simp [hk]
    · simp [hj]
  rw [squares, map_sum]
  simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype I] in
theorem rot_X_ite (hbc : b ≠ c) (i : I) (k : Fin N) : rot b c (fun _ => 1) (X (i, k) : Poly I N) =
    (if k = c then X (i, b) else 0) - if k = b then X (i, c) else 0 := by
  by_cases hc : k = c
  · subst hc
    simp [rot_X_target, hbc.symm]
  by_cases hb : k = b
  · subst hb
    simp [rot_X_source hbc, hbc]
  · simp [rot_X_other hc hb, hc, hb]

/-- The action without potential is invariant under a rotation away from the field. -/
theorem rot_act (hab : a ≠ b) (hca : c ≠ a) (hbc : b ≠ c) (h : I → ℝ) :
    rot b c (fun _ => 1) (act a u v J h (0 : Poly I N)) = 0 := by
  have h1 (e : E) : rot b c (fun _ => 1) (C (J e) * ∑ k, X (u e, k) * X (v e, k) : Poly I N) = 0 := by
    rw [← smul_eq_C_mul, Derivation.map_smul, map_sum]
    simp only [Derivation.leibniz, rot_X_ite hbc, smul_eq_mul, mul_sub, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [show X (u e, c) * X (v e, b) - X (u e, b) * X (v e, c) +
      (X (v e, c) * X (u e, b) - X (v e, b) * X (u e, c)) = (0 : Poly I N) by ring, smul_zero]
  have h2 (i : I) : rot b c (fun _ => 1) (C (h i) * X (i, a) : Poly I N) = 0 := by
    rw [← smul_eq_C_mul, Derivation.map_smul, rot_X_other hca.symm hab, smul_zero]
  rw [act, map_add, map_add, map_sum, map_sum, map_zero, Finset.sum_eq_zero fun e _ => h1 e,
    Finset.sum_eq_zero fun i _ => h2 i, add_zero, add_zero]

theorem total_turn [DecidableEq I] (hab : a ≠ b) (hca : c ≠ a) (hbc : b ≠ c) (h : I → ℝ)
    {w : Poly I N} (hw : w ∈ visible I a b) (i : I) :
    total (act a u v J h 0) (X (i, a) * X (i, c) * w) =
      ∑ j, total (act a u v J h 0) (X (i, a) * X (i, b) * X (j, b) * pderiv (j, c) w) := by
  have h1 := total_rot hbc (fun _ => 1) (act a u v J h 0) (X (i, a) * X (i, b) * w)
  have h2 : rot b c (fun _ => 1) w = ∑ j, X (j, b) * pderiv (j, c) w := by
    rw [rot_eq hbc]
    exact Finset.sum_congr rfl fun j _ => by rw [(hw j).2, map_one, one_mul, mul_zero, sub_zero]
  have h3 : rot b c (fun _ => 1) (X (i, a) * X (i, b) * w) +
      X (i, a) * X (i, b) * w * rot b c (fun _ => 1) (act a u v J h 0) =
      ∑ j, X (i, a) * X (i, b) * X (j, b) * pderiv (j, c) w - X (i, a) * X (i, c) * w := by
    rw [rot_act hab hca hbc, mul_zero, add_zero]
    simp only [Derivation.leibniz, h2, rot_X_source hbc, rot_X_other hca.symm hab, smul_eq_mul,
      map_one, one_mul, mul_zero, add_zero, Finset.mul_sum]
    rw [sub_eq_add_neg]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring
  rw [h3, total_sub, total_sum, sub_eq_zero] at h1
  exact h1.symm

theorem condition_pair (hab : a ≠ b) (h : I → ℝ) (i j : I) (σ : I → Spin N) :
    condition hab (act a u v J h 0) (evC (X (i, b) * X (j, b))) σ = pair a b u v J h σ i j := by
  rw [condition_eq hab (zero_mem _), pair, ← Plane.bracket_const_mul]
  refine congrArg _ (funext fun x => ?_)
  rw [evC_apply, ev_mul, ev_X, ev_X, Plane.place_second, Plane.place_second]
  ring

/-- The mixed reading vanishes with the split reading. -/
theorem triple_eq_zero (hJ : ∀ e, 0 ≤ J e) (hh : 0 ≤ h) (σ : I → Spin N) (i j : I)
    (hs : split a b u v J (fun _ => h) σ i j = 0) : triple a b u v J (fun _ => h) σ i i j = 0 := by
  have hh' : ∀ _ : I, 0 ≤ h := fun _ => hh
  refine le_antisymm ((Plane.triple_le hJ hh' σ i i j).trans ?_) (Plane.triple_nonneg hJ hh' σ i i j)
  have h1 := Plane.split_pair_le (a := a) (b := b) (u := u) (v := v) hJ hh' σ i j
  have h2 := Plane.magnet_pow_four_le_split (a := a) (b := b) (u := u) (v := v) hJ hh' σ i
  have h3 := Plane.pair_nonneg (a := a) (b := b) (u := u) (v := v) hJ hh' σ i j
  have h4 := Plane.magnet_nonneg (a := a) (b := b) (u := u) (v := v) hJ hh' σ i
  rw [hs] at h1
  rcases h3.eq_or_lt with h5 | h5
  · rw [← h5, mul_zero]
  · have h6 : split a b u v J (fun _ => h) σ i i ≤ 0 := by
      by_contra hn
      push Not at hn
      exact absurd h1 (not_le.mpr (mul_pos (mul_pos two_pos hn) h5))
    have h7 : magnet a b u v J (fun _ => h) σ i = 0 :=
      pow_eq_zero_iff four_ne_zero |>.mp (le_antisymm (h2.trans h6) (by positivity))
    rw [h7, zero_mul]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
