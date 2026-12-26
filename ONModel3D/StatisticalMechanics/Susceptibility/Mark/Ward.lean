module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Polynomial

/-! A global infinitesimal rotation moves a field insertion onto a free axis.
With two marked sites the surviving term has one end connected to the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark

open LeeYang MvPolynomial
open FixedCenter.Large.Projection
open ExternalField.Decay (graphAction continuous_graphAction changes_graphAction)
open LayerBridge.Capacity (Changes variation)
open Stiffness.Slab (profile)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {u v : E → V} {J : E → ℝ} {w : V → Fin N → ℝ} {f g : V → ℝ} {i j k : Fin N}

/-- Simultaneous rotation in the plane of two axes. -/
abbrev turn (i j : Fin N) : Derivation ℝ (Poly V N) (Poly V N) := rot i j fun _ => 1

theorem turn_leg_left (hij : i ≠ j) (g : V → ℝ) : turn i j (leg i g) = -leg j g := by
  simp only [turn, leg, ← smul_eq_C_mul, map_sum, Derivation.map_smul, rot_X_source hij,
    map_one, one_mul, smul_neg, Finset.sum_neg_distrib]

theorem turn_leg_right (i j : Fin N) (g : V → ℝ) : turn i j (leg j g) = leg i g := by
  simp only [turn, leg, ← smul_eq_C_mul, map_sum, Derivation.map_smul, rot_X_target, map_one, one_mul]

theorem turn_leg_other (hki : k ≠ i) (hkj : k ≠ j) (g : V → ℝ) : turn i j (leg k g) = 0 := by
  simp only [turn, leg, ← smul_eq_C_mul, map_sum, Derivation.map_smul, rot_X_other hkj hki,
    smul_zero, Finset.sum_const_zero]

theorem ward (hij : i ≠ j) (hi : ∀ x, w x i = 0) (hj : ∀ x, w x j = f x) (p : Poly V N) :
    expect u v J w (turn i j p) = -expect u v J w (p * leg i f) := by
  have ht : Changes i j (fun _ => 1) (graphAction u v J w 0) (projection f i) := by
    unfold projection
    simpa [LayerBridge.Capacity.current, ExternalField.Decay.torque, hj] using
      changes_graphAction (f := fun _ => 1) (u := u) (v := v) (J := J)
        hij hi (A := 0) (fun _ => rfl)
  have h := variation (continuous_graphAction ..) (continuous_projection f i) (continuous_ev p)
    (continuous_ev _) ht (changes_ev hij (fun _ => 1) p)
  rw [expect_apply, expect_apply, funext (ev_mul p _), funext (ev_leg i f)]
  exact h

theorem ward_free (hij : i ≠ j) (hi : ∀ x, w x i = 0) (hj : ∀ x, w x j = 0) (p : Poly V N) :
    expect u v J w (turn i j p) = 0 := by
  rw [ward (f := 0) hij hi hj]
  simp [leg]

theorem ward_pair (hij : i ≠ j) (hi : ∀ x, w x i = 0) (hj : ∀ x, w x j = f x)
    {p : Poly V N} (hp : turn i j p = 0) (a b : V) :
    expect u v J w (pairing j i a b * p) =
      expect u v J w (X (a,i) * X (b,j) * p * leg i f) := by
  have he : turn i j (X (a,i) * X (b,j) * p) = -(pairing j i a b * p) := by
    simp only [turn] at hp ⊢
    simp only [Derivation.leibniz, smul_eq_mul, hp, rot_X_source hij, rot_X_target, map_one,
      one_mul, pairing]
    ring
  have h := ward (u := u) (v := v) (J := J) hij hi hj (X (a,i) * X (b,j) * p)
  rwa [he, map_neg, neg_inj] at h

theorem ward_single (hij : i ≠ j) (hi : ∀ x, w x i = 0) (hj : ∀ x, w x j = f x)
    {p : Poly V N} (hp : turn i j p = 0) (a : V) :
    expect u v J w (X (a,j) * p) = expect u v J w (X (a,i) * p * leg i f) := by
  have he : turn i j (X (a,i) * p) = -(X (a,j) * p) := by
    simp only [turn] at hp ⊢
    simp only [Derivation.leibniz, smul_eq_mul, hp, rot_X_source hij, map_one, one_mul]
    ring
  have h := ward (u := u) (v := v) (J := J) hij hi hj (X (a,i) * p)
  rwa [he, map_neg, neg_inj] at h

variable [DecidableEq V] {D : ℝ} (A : Frame N V E D)

omit [Fintype V] in
theorem free_k (f : V → ℝ) (x : V) : (A.w + profile A.i f) x A.k = 0 := by
  simp [profile, A.free_k, A.ik.symm]

omit [Fintype V] in
theorem along_i (f : V → ℝ) (x : V) : (A.w + profile A.i f) x A.i = f x := by
  simp [profile, A.free_i]

theorem free_pairing (f : V → ℝ) (a b : V) :
    read A f (X (a,A.k) * X (b,A.k)) = A.T f a b := by
  have h := ward_free (u := A.u) (v := A.v) (J := A.J) A.jk (Probe.free A f)
    (free_k A f) (X (a,A.j) * X (b,A.k))
  have he : turn A.j A.k (X (a,A.j) * X (b,A.k) : Poly V N) = pairing A.j A.k a b := by
    simp only [turn, Derivation.leibniz, smul_eq_mul, rot_X_source A.jk, rot_X_target, map_one,
      one_mul, pairing]
    ring
  rw [he, pairing, map_sub, sub_eq_zero] at h
  exact h.symm.trans (read_T A f a b)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark
end
