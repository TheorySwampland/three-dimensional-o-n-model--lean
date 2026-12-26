module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Copies

/-! Fixing the radii in the real-field comparison under a negative on-site potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick

open Finset Function MeasureTheory Filter Stiffness Stiffness.Predict Large.Wick Large.Radial
open LeeYang (prior)
open scoped InnerProductSpace Topology

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
  {J : V → V → ℝ} {h : V → SpinSpace N} {B : V → Matrix (Fin N) (Fin N) ℝ}

variable {d : V → ℝ} {τ : Type} [Fintype τ] [DecidableEq τ]
  {G : V × Fin N → V × Fin N → ℝ}

variable (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
  (hB : ∀ x, (B x).PosSemidef)
include hJ hJ0 hB

/-- The bound with a power of the peak as a weight. -/
theorem peak_covariance_le {ρ : V → ℝ}
    (hρ : ∀ x, 0 < ρ x) (i j : V) {u w : Fin N → ℝ} (hu : ∑ k, u k ^ 2 ≤ 1) (hw : ∑ k, w k ^ 2 ≤ 1)
    {n : ℕ} (hn : ∀ y, rate J y < 2 * n / ρ y ^ 2) :
    (∫ r, peak ρ r ^ n * mass J h (weight B) r) *
        ((∫ r, peak ρ r ^ n * weighted J h (weight B) (fun y => dot u (y i) * dot w (y j)) r) -
          ∫ r, peak ρ r ^ n * through J h (weight B) i j r) ≤
      (∫ r, peak ρ r ^ n * weighted J h (weight B) (fun y => dot u (y i)) r) *
        ∫ r, peak ρ r ^ n * weighted J h (weight B) (fun y => dot w (y j)) r := by
  obtain ⟨k, _, hkr⟩ := peak_pow hρ n
  let S : Finset ((V × Fin n) ⊕ Bool) := univ.map Embedding.inl
  let π : (V × Fin n) ⊕ Bool → V := Sum.elim Prod.fst fun b => if b then i else j
  let z : (V × Fin n) ⊕ Bool → Fin N → ℝ := Sum.elim (fun _ _ => 0) fun b => if b then u else w
  have hz (a) : ∑ l, z a l ^ 2 ≤ 1 := by
    rcases a with a | a
    · simp [z]
    · cases a
      · simpa [z] using hw
      · simpa [z] using hu
  have hsq (r : V → ℝ) : square π S r = ∏ y, (r y ^ 2) ^ n := by
    simp only [square, S, prod_map, Embedding.inl_apply, π, Sum.elim_inl]
    rw [Fintype.prod_prod_type]
    simp
  have hm (f : (V → ℝ) → ℝ) : ∫ r, peak ρ r ^ n * f r =
      k * moment (fun y => 2 * n / ρ y ^ 2) π S f := by
    rw [moment, ← integral_const_mul]
    congr 1
    funext r
    rw [hkr r, hsq]
    ring
  have h1 := moment_covariance_le (h := h) hJ hJ0 hn hB π (S := S) (i := .inr true) (j := .inr false)
    (by simp [S]) (by simp [S]) (by simp) z hz
  simp only [hm]
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg k)
  simp only [z, π, Sum.elim_inr, ite_true, Bool.false_eq_true, ite_false] at h2
  linarith

/-- The covariance bound at prescribed positive amplitudes. -/
theorem shell_covariance_le {ρ : V → ℝ} (hρ : ∀ x, 0 < ρ x) (i j : V) {u w : Fin N → ℝ}
    (hu : ∑ k, u k ^ 2 ≤ 1) (hw : ∑ k, w k ^ 2 ≤ 1) :
    mass J h (weight B) ρ * (weighted J h (weight B) (fun y => dot u (y i) * dot w (y j)) ρ - through J h (weight B) i j ρ) ≤
      weighted J h (weight B) (fun y => dot u (y i)) ρ * weighted J h (weight B) (fun y => dot w (y j)) ρ := by
  have hκ := rate_nonneg hJ0
  have hv : Tame (rate J) (mass J h (weight B)) := tame_mass hB hJ hJ0
  have hv₀ : Tame (rate J) (Predict.vacuum J h) := tame_vacuum hJ hJ0
  have hd {u : Fin N → ℝ} (hu : ∑ k, u k ^ 2 ≤ 1) (i : V) (r : V → ℝ) (σ : V → Spin N) :
      |dot u (joined (r, σ) i)| ≤ |r i| := by
    refine abs_le_of_sq_le_sq ?_ (abs_nonneg _)
    refine (sum_mul_sq_le_sq_mul_sq univ u _).trans ?_
    rw [← norm_joined r σ i, EuclideanSpace.real_norm_sq_eq]
    exact mul_le_of_le_one_left (sum_nonneg fun k _ => sq_nonneg _) hu
  have hc (u : Fin N → ℝ) (i : V) : Continuous fun y : V → SpinSpace N => dot u (y i) := by
    unfold dot
    fun_prop
  have hr {f : (V → ℝ) → ℝ} (hf : Tame (rate J) f) (i : V) :
      Tame (rate J) fun r => |r i| * f r := by simpa using tame_radial hf i 1
  have h1 {u : Fin N → ℝ} (hu : ∑ k, u k ^ 2 ≤ 1) (i : V) :
      Tame (rate J) (weighted J h (weight B) fun y => dot u (y i)) :=
    tame_value hB hJ hJ0 (hc u i) (hr hv₀ i) (fun r => abs_nonneg _) (hd hu i)
  have h2 : Tame (rate J) (weighted J h (weight B) fun y => dot u (y i) * dot w (y j)) :=
    tame_value hB (g := fun r => |r i| * |r j|) hJ hJ0 ((hc u i).mul (hc w j))
      (by simpa only [mul_assoc] using hr (hr hv₀ j) i) (fun r => by positivity) fun r σ => by
        rw [abs_mul]
        exact mul_le_mul (hd hu i r σ) (hd hw j r σ) (abs_nonneg _) (abs_nonneg _)
  refine le_of_tendsto_of_tendsto
    ((tendsto_peak hρ hκ hv shell_abs).mul ((tendsto_peak hρ hκ h2 shell_abs).sub
      (tendsto_peak hρ hκ (tame_through hB hJ hJ0 i j) (path_abs (fun i r => by simp only [Mark.pin,mass,shell_abs]) i))))
    ((tendsto_peak hρ hκ (h1 hu i) shell_abs).mul (tendsto_peak hρ hκ (h1 hw j) shell_abs)) ?_
  have hev : ∀ᶠ n : ℕ in atTop, ∀ y, rate J y < 2 * n / ρ y ^ 2 := by
    refine eventually_all.mpr fun y => ?_
    have h1 : 0 < ρ y ^ 2 := by have := hρ y; positivity
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (rate J y * ρ y ^ 2))] with n hn
    rw [lt_div_iff₀ h1]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  filter_upwards [hev] with n hn
  have h := peak_covariance_le (h := h) hJ hJ0 hB hρ i j hu hw hn
  rw [← sub_div, div_mul_div_comm, div_mul_div_comm]
  exact div_le_div_of_nonneg_right h (mul_self_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick
end
