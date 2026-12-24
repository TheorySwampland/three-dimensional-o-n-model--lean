module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Restrict
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Transfer
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Moment
import Mathlib.Algebra.Order.Chebyshev

/-! The reduced divergence at a wide site is paid by the second derivatives
and the differences across its edges,
uniform-phase-diagram/arm/lift.md, lines 67–82. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift

open MvPolynomial LeeYang PhaseDiagram Projection
open Plane (radius radius_nonneg radius_le_one split magnet split_nonneg magnet_nonneg)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {S : Finset I} {d : ℕ} {k K : ℝ} {ψ : Poly I N}

/-- The square of the second derivatives at two sites. -/
def hess (a b : Fin N) (ψ : Poly I N) (σ : I → Spin N) (i j : I) : ℝ :=
  ∑ k ∈ outside a b, ∑ l ∈ outside a b, ev (pderiv (i, k) (pderiv (j, l) ψ)) σ ^ 2

/-- The square of the difference of the gradient across an edge. -/
def jump (a b : Fin N) (u v : E → I) (ψ : Poly I N) (σ : I → Spin N) (e : E) : ℝ :=
  ∑ k ∈ outside a b, (ev (pderiv (u e, k) ψ) σ - ev (pderiv (v e, k) ψ) σ) ^ 2

omit [Fintype I] [DecidableEq I] [Fintype E] in
theorem hess_nonneg (σ : I → Spin N) (i j : I) : 0 ≤ hess a b ψ σ i j :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype I] [DecidableEq I] [Fintype E] in
theorem jump_nonneg (σ : I → Spin N) (e : E) : 0 ≤ jump a b u v ψ σ e :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq I] in
/-- The conditioned remainder controls the second derivatives and the jumps. -/
theorem rest_ge (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (σ : I → Spin N) :
    ∑ i, split a b u v J h σ i i * hess a b ψ σ i i +
        ∑ e, J e * split a b u v J h σ (u e) (v e) * jump a b u v ψ σ e ≤
      rest hab u v J h 0 ψ σ := by
  have h0 : rest hab u v J h 0 ψ σ =
      ∑ i, ∑ k ∈ outside a b, magnet a b u v J h σ i * (h i * ev (pderiv (i, k) ψ) σ ^ 2) +
        ∑ i, ∑ j, split a b u v J h σ i j * hess a b ψ σ i j +
        ∑ e, split a b u v J h σ (u e) (v e) * (J e * jump a b u v ψ σ e) := by
    have hz := zero_mem (visible I a b)
    simp only [rest, ContinuousMap.add_apply, ContinuousMap.sum_apply,
      ContinuousMap.mul_apply, evC_apply, condition_first hab hz, condition_pairing hab hz,
      map_zero, mul_zero, Finset.sum_const_zero, sub_zero, ev_mul, ev_C, ev_pow, ev_sum,
      ev_sub, hess, jump]
  rw [h0]
  have h1 : 0 ≤ ∑ i, ∑ k ∈ outside a b,
      magnet a b u v J h σ i * (h i * ev (pderiv (i, k) ψ) σ ^ 2) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (magnet_nonneg hJ hh σ i) (mul_nonneg (hh i) (sq_nonneg _))
  have h2 : ∑ i, split a b u v J h σ i i * hess a b ψ σ i i ≤
      ∑ i, ∑ j, split a b u v J h σ i j * hess a b ψ σ i j :=
    Finset.sum_le_sum fun i _ => Finset.single_le_sum
      (f := fun j => split a b u v J h σ i j * hess a b ψ σ i j)
      (fun j _ => mul_nonneg (split_nonneg hJ hh σ i j) (hess_nonneg σ i j)) (Finset.mem_univ i)
  have h3 : ∑ e, J e * split a b u v J h σ (u e) (v e) * jump a b u v ψ σ e =
      ∑ e, split a b u v J h σ (u e) (v e) * (J e * jump a b u v ψ σ e) :=
    Finset.sum_congr rfl fun e _ => by ring
  linarith only [h1, h2, h3]

omit [Fintype I] in
theorem ev_shift (σ : I → Spin N) (i : I) : ev (shift a b u v J 0 ψ i) σ =
    ∑ k ∈ outside a b, ev (pderiv (i, k) (pderiv (i, k) ψ)) σ +
      ∑ e, J e * ((if u e = i then ∑ k ∈ outside a b, (ev (pderiv (u e, k) ψ) σ -
        ev (pderiv (v e, k) ψ) σ) * (σ (v e)).val k else 0) +
          if v e = i then ∑ k ∈ outside a b, (ev (pderiv (v e, k) ψ) σ -
            ev (pderiv (u e, k) ψ) σ) * (σ (u e)).val k else 0) := by
  have hi (p : Prop) [Decidable p] (q : Poly I N) :
      ev (if p then q else 0) σ = if p then ev q σ else 0 := by
    split_ifs
    · rfl
    · exact ev_zero σ
  simp only [shift, reduced, map_zero, mul_zero, add_zero, ev_add, ev_sum, ev_mul, ev_C, ev_X,
    ev_sub, hi]

omit [Fintype I] [Fintype E] [DecidableEq I] in
/-- The pairing with the visible coordinates of a unit spin. -/
theorem pairing_sq_le (f : Fin N → ℝ) (s : Spin N) :
    (∑ k ∈ outside a b, f k * s.val k) ^ 2 ≤ ∑ k ∈ outside a b, f k ^ 2 := by
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  refine mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
  have hs : ∑ k, s.val k ^ 2 = 1 := by
    have h := s.2
    rw [mem_sphere_zero_iff_norm] at h
    have h2 := EuclideanSpace.norm_sq_eq s.val
    refine Eq.trans ?_ (h2.symm.trans (by rw [h, one_pow]))
    exact Finset.sum_congr rfl fun k _ => (sq_abs _).symm
  exact (Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _).trans_eq hs

/-- The constant of the absorption. -/
def cost (N : ℕ+) (d : ℕ) (k K : ℝ) : ℝ := 2 * N + 2 * (d * K) / ratio k

theorem cost_pos {k K : ℝ} (hk : 0 < k) (hK : 0 ≤ K) : 0 < cost N d k K := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr N.pos
  have hr := ratio_pos hk
  unfold cost
  positivity

/-- The reduced divergence at a wide site. -/
theorem shift_le (hl : Local u v J h S d k K) (hk : 0 < k) (hK : 0 ≤ K) (σ : I → Spin N) {i : I}
    (hi : i ∈ wide a b u v J S σ) :
    split a b u v J h σ i i * ev (shift a b u v J 0 ψ i) σ ^ 2 ≤
      cost N d k K * (split a b u v J h σ i i * hess a b ψ σ i i +
        ∑ e ∈ star u v J i, J e * split a b u v J h σ (u e) (v e) * jump a b u v ψ σ e) := by
  obtain ⟨hiS, hr⟩ := mem_wide.mp hi
  let p := split a b u v J h σ i i
  have hp : 0 ≤ p := split_nonneg hl.coupling_nonneg hl.field_nonneg σ i i
  let D := ∑ k ∈ outside a b, ev (pderiv (i, k) (pderiv (i, k) ψ)) σ
  let t (e : E) : ℝ := (if u e = i then ∑ k ∈ outside a b, (ev (pderiv (u e, k) ψ) σ -
      ev (pderiv (v e, k) ψ) σ) * (σ (v e)).val k else 0) +
    if v e = i then ∑ k ∈ outside a b, (ev (pderiv (v e, k) ψ) σ -
      ev (pderiv (u e, k) ψ) σ) * (σ (u e)).val k else 0
  have hD : D ^ 2 ≤ N * hess a b ψ σ i i := by
    have h1 : D ^ 2 ≤ (outside a b).card * ∑ k ∈ outside a b,
        ev (pderiv (i, k) (pderiv (i, k) ψ)) σ ^ 2 := sq_sum_le_card_mul_sum_sq
    have h2 : ((outside a b).card : ℝ) ≤ N := by
      have := Finset.card_le_univ (outside a b)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h3 : ∑ k ∈ outside a b, ev (pderiv (i, k) (pderiv (i, k) ψ)) σ ^ 2 ≤ hess a b ψ σ i i :=
      Finset.sum_le_sum fun k hk => Finset.single_le_sum
        (f := fun l => ev (pderiv (i, k) (pderiv (i, l) ψ)) σ ^ 2) (fun l _ => sq_nonneg _) hk
    exact h1.trans (mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  have hne {e : E} (he : e ∈ star u v J i) : u e ≠ v e := fun huv => by
    obtain ⟨hJ, h1⟩ := mem_star.mp he
    refine hl.independent e hJ ?_
    rcases h1 with h1 | h1
    · exact ⟨h1 ▸ hiS, huv ▸ h1 ▸ hiS⟩
    · exact ⟨huv ▸ h1 ▸ hiS, h1 ▸ hiS⟩
  have ht {e : E} (he : e ∈ star u v J i) : t e ^ 2 ≤ jump a b u v ψ σ e := by
    rcases (mem_star.mp he).2 with h1 | h1
    · have h2 : v e ≠ i := fun h2 => hne he (h1.trans h2.symm)
      simp only [t, ite_eq_left h1, ite_eq_right h2, add_zero]
      exact pairing_sq_le _ _
    · have h2 : u e ≠ i := fun h2 => hne he (h2.trans h1.symm)
      simp only [t, ite_eq_left h1, ite_eq_right h2, zero_add]
      refine (pairing_sq_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
      ring
  have hT : ∑ e, J e * t e = ∑ e ∈ star u v J i, J e * t e := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_).symm
    by_cases hJ : J e = 0
    · rw [hJ, zero_mul]
    · have h1 : ¬(u e = i ∨ v e = i) := fun h1 => he (mem_star.mpr ⟨hJ, h1⟩)
      push Not at h1
      simp only [t, ite_eq_right h1.1, ite_eq_right h1.2, add_zero, mul_zero]
  have hT2 : (∑ e, J e * t e) ^ 2 ≤ d * K * ∑ e ∈ star u v J i, J e * jump a b u v ψ σ e := by
    rw [hT]
    have h1 : (∑ e ∈ star u v J i, J e * t e) ^ 2 ≤
        (∑ e ∈ star u v J i, J e) * ∑ e ∈ star u v J i, J e * t e ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun e _ => hl.coupling_nonneg e)
        (fun e _ => mul_nonneg (hl.coupling_nonneg e) (sq_nonneg _)) fun e _ => (by ring : _ = _).le
    refine h1.trans (mul_le_mul (hl.strength hK hiS (Near.refl i)) ?_ ?_ (by positivity))
    · exact Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (ht he) (hl.coupling_nonneg e)
    · exact Finset.sum_nonneg fun e _ => mul_nonneg (hl.coupling_nonneg e) (sq_nonneg _)
  have hq {e : E} (he : e ∈ star u v J i) :
      ratio k * p ≤ split a b u v J h σ (u e) (v e) := by
    obtain ⟨hJ, h1⟩ := mem_star.mp he
    have hw := near_ends (u := u) (v := v) hJ h1
    rcases h1 with h1 | h1
    · have h2 := split_transfer (a := a) (b := b) (u := u) (v := v) hl.coupling_nonneg hl.field_nonneg hk.le σ
        (i := i) (j := v e) (by rw [← h1]; exact hne he) (Or.inl ⟨h1, rfl⟩)
        (hl.lower e hJ (Or.inl (h1 ▸ hiS))) (hr i (Near.refl i)) (hr _ hw.2)
      rw [h1]
      exact h2
    · have h2 := split_transfer (a := a) (b := b) (u := u) (v := v) hl.coupling_nonneg hl.field_nonneg hk.le σ
        (i := i) (j := u e) (by rw [← h1]; exact (hne he).symm) (Or.inr ⟨rfl, h1⟩)
        (hl.lower e hJ (Or.inr (h1 ▸ hiS))) (hr i (Near.refl i)) (hr _ hw.1)
      rw [Plane.split_comm, h1]
      exact h2
  have hR := ratio_pos hk
  have h4 : p * ∑ e ∈ star u v J i, J e * jump a b u v ψ σ e ≤ (ratio k)⁻¹ *
      ∑ e ∈ star u v J i, J e * split a b u v J h σ (u e) (v e) * jump a b u v ψ σ e := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have h5 := mul_le_mul_of_nonneg_left (hq he)
      (mul_nonneg (inv_nonneg.mpr hR.le) (mul_nonneg (hl.coupling_nonneg e)
        (jump_nonneg (a := a) (b := b) (u := u) (v := v) (ψ := ψ) σ e)))
    have h6 : (ratio k)⁻¹ * (J e * jump a b u v ψ σ e) * (ratio k * p) =
        (ratio k)⁻¹ * ratio k * (p * (J e * jump a b u v ψ σ e)) := by ring
    rw [h6, inv_mul_cancel₀ hR.ne', one_mul] at h5
    exact h5.trans_eq (by ring)
  let H := hess a b ψ σ i i
  let Q := ∑ e ∈ star u v J i, J e * split a b u v J h σ (u e) (v e) * jump a b u v ψ σ e
  have hH : 0 ≤ H := hess_nonneg σ i i
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun e _ => mul_nonneg (mul_nonneg (hl.coupling_nonneg e)
    (split_nonneg hl.coupling_nonneg hl.field_nonneg σ _ _)) (jump_nonneg σ e)
  have hdK : (0 : ℝ) ≤ d * K := by positivity
  rw [ev_shift]
  change p * (D + ∑ e, J e * t e) ^ 2 ≤ cost N d k K * (p * H + Q)
  have h7 : (D + ∑ e, J e * t e) ^ 2 ≤ 2 * D ^ 2 + 2 * (∑ e, J e * t e) ^ 2 := by
    linarith only [sq_nonneg (D - ∑ e, J e * t e), add_sq D (∑ e, J e * t e),
      sub_sq D (∑ e, J e * t e)]
  have h8 := mul_le_mul_of_nonneg_left h7 hp
  have h9 := mul_le_mul_of_nonneg_left hD hp
  have h10 := mul_le_mul_of_nonneg_left hT2 hp
  have h11 := mul_le_mul_of_nonneg_left h4 hdK
  have h12 : 0 ≤ 2 * (d * K) / ratio k * (p * H) := by positivity
  have h13 : 0 ≤ 2 * (N : ℝ) * Q := by positivity
  have h14 : cost N d k K * (p * H + Q) = 2 * N * (p * H) + 2 * (d * K * ((ratio k)⁻¹ * Q)) +
      2 * (d * K) / ratio k * (p * H) + 2 * N * Q := by
    unfold cost
    ring
  rw [h14]
  linarith only [h8, h9, h10, h11, h12, h13]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift
end
