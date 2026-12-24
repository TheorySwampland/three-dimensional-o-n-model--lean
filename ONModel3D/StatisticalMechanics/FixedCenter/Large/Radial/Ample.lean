module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Band
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Expansion

/-! The coefficients of the radial drift are sums of polynomial bands and positive
on the box, uniform-phase-diagram/arm/radial.md, lines 125–145. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection (Poly ev ev_add ev_mul ev_pow ev_C ev_X continuous_ev total)

section Site

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {i : I} {S₀ : Poly I N}
  {Q : Fin N → Poly I N}

/-- The second moment of an uncoupled spin along the force. -/
theorem total_axis_link (hS : Free i S₀) (hQ : ∀ k, Free i (Q k)) (c : Fin N) :
    (N : ℝ) * total S₀ (X (i, c) * link i Q) = total S₀ (Q c) := by
  have h := total_stokes S₀ (link i Q) i c
  have h0 : total S₀ 0 = 0 := by simp [total]
  rw [hS.euler, hS c, mul_zero, sub_zero, mul_zero, h0, euler_link hQ, pderiv_link hQ] at h
  linarith only [h]

end Site

variable {I E P : Type} [Fintype I] [Fintype E] [Fintype P] [DecidableEq I] [DecidableEq P]
  {N : ℕ+} {a : Fin N} {R : ℝ}

namespace Frame

variable (M : Frame I E P)

/-- The coefficient of the drift at one new site. -/
def ample (a : Fin N) (p : P) : C(P → ℝ, ℝ) :=
  (2 / ((N : ℝ) - 1)) • (M.moment a (M.swing a p) * densityC)

/-- One band of the coefficient. -/
def bandPoly (a : Fin N) (p : P) (D : ℕ) : MvPolynomial P ℝ :=
  C (2 / ((N : ℝ) - 1) * (D.factorial : ℝ)⁻¹) * M.layerPoly a p D

/-- The transverse force and the first moment. -/
theorem length_mul_swing (a : Fin N) (p : P) (t : P → ℝ) :
    t p * M.moment a (M.swing a p) t = ((N : ℝ) - 1) * M.moment a (X (Sum.inr p, a)) t := by
  have h := total_axis (c := a) (f := 1) (M.free_action a t p) (M.free_force a p p)
    (fun k => by simp) (t p)
  rw [show link (Sum.inr p) (M.force a p) = M.lean a p from rfl, ← M.action_update a t p (t p),
    Function.update_eq_self, mul_one, one_mul] at h
  exact h.symm

theorem swing_pos {M : Frame I E P} (hM : M.Ferromagnetic) (hp : 0 < M.pull) (hN : 2 ≤ (N : ℕ))
    (a : Fin N) (p : P) {t : P → ℝ} (ht : ∀ q, 0 ≤ t q) : 0 < M.moment a (M.swing a p) t := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  let S := M.action a (Function.update t p 0)
  have h0 := update_nonneg ht p (le_refl (0 : ℝ))
  have hx : 0 < M.push a p t := by
    refine lt_of_lt_of_le (mul_pos hp (M.moment_pos a (Function.update t p 0))) ?_
    rw [push_eq]
    exact le_add_of_nonneg_left (mul_nonneg (hM.strength p) (add_nonneg
      (axis_nonneg hM a h0 _) (axis_nonneg hM a h0 _)))
  have h1 : (N : ℝ) * total S (X (Sum.inr p, a) * M.lean a p) = M.push a p t :=
    total_axis_link (M.free_action a t p) (M.free_force a p p) a
  rcases (ht p).eq_or_lt with h | h
  · have ht' : Function.update t p 0 = t := by rw [h, Function.update_eq_self]
    have h2 : M.moment a (M.swing a p) t = M.push a p t - total S (X (Sum.inr p, a) * M.lean a p) := by
      rw [swing, moment_sub, ContinuousMap.sub_apply, push, moment_apply, moment_apply, moment_apply,
        ht']
      simp only [S, ht']
    rw [h2]
    have h3 : 0 ≤ total S (X (Sum.inr p, a) * M.lean a p) :=
      total_nonneg (positive_action hM a h0) ((positive_X _).mul (positive_lean hM a p))
    nlinarith only [h1, hx, h3, hN2]
  · have h2 := sum_total_le (positive_action hM a h0)
      ((positive_C (ht p)).mul (positive_lean hM a p)) (positive_X (Sum.inr p, a)) {1}
    rw [Finset.sum_singleton, pow_one, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      show X (Sum.inr p, a) * (C (t p) * M.lean a p) =
        C (t p) * (X (Sum.inr p, a) * M.lean a p) by ring, total_C_mul,
      ← M.action_update a t p (t p), Function.update_eq_self] at h2
    have h3 : 0 < total S (X (Sum.inr p, a) * M.lean a p) :=
      pos_of_mul_pos_right (h1.symm ▸ hx) (by linarith only [hN2])
    have h4 : 0 < M.moment a (X (Sum.inr p, a)) t := (mul_pos h h3).trans_le h2
    have h5 := M.length_mul_swing a p t
    refine pos_of_mul_pos_right (a := t p) ?_ h.le
    rw [h5]
    exact mul_pos (by linarith only [hN2]) h4

omit [DecidableEq I] [DecidableEq P] in
theorem total_full (a : Fin N) (t : P → ℝ) (q : Poly (I ⊕ P) N) :
    total (M.full a t) q = M.moment a q t * density t := by
  rw [moment_apply, total, total, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [full, ev_add, ev_C, Real.exp_add, density]
  ring

omit [DecidableEq I] [DecidableEq P] in
theorem continuous_full (a : Fin N) :
    Continuous fun x : (P → ℝ) × (I ⊕ P → Spin N) => ev (M.full a x.1) x.2 := by
  have h2 : Continuous fun x : (P → ℝ) × (I ⊕ P → Spin N) => -∑ p, x.1 p ^ 2 / 2 :=
    (continuous_finsetSum _ fun p _ =>
      (((continuous_apply p).comp continuous_fst).pow 2).div_const 2).neg
  refine ((M.continuous_action a).add h2).congr fun x => ?_
  rw [full, ev_add, ev_C]
  rfl

omit [DecidableEq I] [DecidableEq P] in
theorem exists_full_bound (a : Fin N) (R : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : P → ℝ,
    (∀ q, 0 ≤ t q) → (∀ q, t q ≤ R) → ∀ σ, |ev (M.full a t) σ| ≤ B := by
  have hK : IsCompact (Set.univ.pi fun _ : P => Set.Icc (0 : ℝ) R) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨B, hB⟩ := (hK.prod (isCompact_univ (X := I ⊕ P → Spin N))).exists_bound_of_continuousOn
    (M.continuous_full a).continuousOn
  refine ⟨|B|, abs_nonneg B, fun t h0 h1 σ => (hB (t, σ) ⟨fun q _ => ⟨h0 q, h1 q⟩, Set.mem_univ σ⟩).trans
    (le_abs_self B)⟩

omit [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq P] in
theorem exists_swing_bound (a : Fin N) : ∃ r : ℝ, 0 ≤ r ∧ ∀ (p : P) (σ : I ⊕ P → Spin N),
    |ev (M.swing a p) σ| ≤ r := by
  have hr (p : P) : ∃ r : ℝ, ∀ σ : I ⊕ P → Spin N, ‖ev (M.swing a p) σ‖ ≤ r := by
    obtain ⟨r, hr⟩ := (isCompact_univ (X := I ⊕ P → Spin N)).exists_bound_of_continuousOn
      (continuous_ev (M.swing a p)).continuousOn
    exact ⟨r, fun σ => hr σ (Set.mem_univ σ)⟩
  choose r hr using hr
  exact ⟨∑ p, |r p|, Finset.sum_nonneg fun p _ => abs_nonneg _, fun p σ =>
    (hr p σ).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun q _ => abs_nonneg (r q)) (Finset.mem_univ p)))⟩

/-- The bands sum to the coefficient, with uniform factorial decay. -/
theorem exists_bands {M : Frame I E P} (hM : M.Ferromagnetic) (hp : 0 < M.pull)
    (hN : 2 ≤ (N : ℕ)) (a : Fin N) (R : ℝ) :
    ∃ r B : ℝ, Bands R r B (M.bandPoly a) (M.ample a) := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith only [this]
  obtain ⟨B, hB0, hB⟩ := M.exists_full_bound a R
  obtain ⟨r', hr0, hr'⟩ := M.exists_swing_bound a
  refine ⟨2 / ((N : ℝ) - 1) * r', B, ?_⟩
  refine
    { degree := fun p D => ?_
      size_nonneg := by positivity
      rate_nonneg := hB0
      bound := fun p D t h0 h1 => ?_
      sum := fun p t h0 h1 => ?_
      pos := fun p t h0 _ => ?_ }
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact M.totalDegree_layerPoly a p D
  · have h2 := hB t h0 h1
    have h3 : |val (M.layerPoly a p D) t| ≤ r' * B ^ D := by
      rw [val_layerPoly]
      refine (abs_integral_le_integral_abs).trans ((integral_mono
        (Projection.integrable_ev _).abs (integrable_const (r' * B ^ D)) fun σ => ?_).trans_eq
          (by simp))
      dsimp only
      rw [ev_mul, ev_pow, abs_mul, abs_pow]
      exact mul_le_mul (hr' p σ) (pow_le_pow_left₀ (abs_nonneg _) (h2 σ) D)
        (by positivity) hr0
    have hf : (0 : ℝ) < D.factorial := Nat.cast_pos.mpr D.factorial_pos
    have h4 : 0 ≤ 2 / ((N : ℝ) - 1) * (D.factorial : ℝ)⁻¹ := by positivity
    rw [bandPoly, map_mul, ContinuousMap.mul_apply, val_apply, eval_C, abs_mul, abs_of_nonneg h4]
    refine (mul_le_mul_of_nonneg_left h3 h4).trans (le_of_eq ?_)
    field_simp
  · have h2 := (hasSum_total (0 : Poly (I ⊕ P) N) (M.full a t) (M.swing a p)).mul_left
      (2 / ((N : ℝ) - 1))
    rw [zero_add, total_full] at h2
    refine h2.congr_fun fun D => ?_
    rw [bandPoly, map_mul, ContinuousMap.mul_apply, val_apply, eval_C, val_layerPoly,
      total_zero_action, mul_assoc]
  · exact mul_pos (by positivity) (mul_pos (swing_pos hM hp hN a p h0) (density_pos t))

end Frame


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
