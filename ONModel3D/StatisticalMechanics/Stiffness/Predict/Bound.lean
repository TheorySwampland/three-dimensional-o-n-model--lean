module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Copies
public import ONModel3D.StatisticalMechanics.LeeYang.Potential
import Mathlib.Tactic

/-! The covariance of two spins in arbitrary real fields is at most the kernel of
the marked open paths, continuity/real-wick.md, (1). High powers of a peak fix
the amplitudes, and the bound at unit amplitudes is the bound for the spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open Finset Function MeasureTheory Filter FixedCenter.Large.Wick
open LeeYang (prior)
open scoped InnerProductSpace Topology

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {h : V → SpinSpace N}

/-- The bound with a power of the peak as a weight. -/
private theorem peak_covariance_le (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) {ρ : V → ℝ}
    (hρ : ∀ x, 0 < ρ x) (i j : V) {u w : Fin N → ℝ} (hu : ∑ k, u k ^ 2 ≤ 1) (hw : ∑ k, w k ^ 2 ≤ 1)
    {n : ℕ} (hn : ∀ y, rate J y < 2 * n / ρ y ^ 2) :
    (∫ r, peak ρ r ^ n * vacuum J h r) *
        ((∫ r, peak ρ r ^ n * shell J h (fun y => dot u (y i) * dot w (y j)) r) -
          ∫ r, peak ρ r ^ n * openPath J h i j r) ≤
      (∫ r, peak ρ r ^ n * shell J h (fun y => dot u (y i)) r) *
        ∫ r, peak ρ r ^ n * shell J h (fun y => dot w (y j)) r := by
  obtain ⟨k, hk, hkr⟩ := peak_pow hρ n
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
  have h1 := moment_covariance_le (h := h) hJ hJ0 hn π (S := S) (i := .inr true) (j := .inr false)
    (by simp [S]) (by simp [S]) (by simp) z hz
  simp only [hm]
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg k)
  simp only [z, π, Sum.elim_inr, ite_true, Bool.false_eq_true, ite_false] at h2
  linarith

variable (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
include hJ hJ0

omit [DecidableEq V] in
theorem tame_shell_of_abs_le {f : (V → SpinSpace N) → ℝ} (hf : Continuous f) {g : (V → ℝ) → ℝ}
    (hg : Tame (rate J) fun r => g r * vacuum J h r) (h0 : ∀ r, 0 ≤ g r)
    (hfg : ∀ r (σ : V → Spin N), |f (joined (r, σ))| ≤ g r) : Tame (rate J) (shell J h f) := by
  have _ := hJ
  have _ := hJ0
  refine hg.of_abs_le (continuous_shell hf) fun r => ?_
  rw [abs_mul, abs_of_nonneg (h0 r), abs_of_nonneg (vacuum_nonneg r)]
  exact abs_shell_le hf (hfg r)

/-- The covariance bound at prescribed positive amplitudes. -/
theorem shell_covariance_le {ρ : V → ℝ} (hρ : ∀ x, 0 < ρ x) (i j : V) {u w : Fin N → ℝ}
    (hu : ∑ k, u k ^ 2 ≤ 1) (hw : ∑ k, w k ^ 2 ≤ 1) :
    vacuum J h ρ * (shell J h (fun y => dot u (y i) * dot w (y j)) ρ - openPath J h i j ρ) ≤
      shell J h (fun y => dot u (y i)) ρ * shell J h (fun y => dot w (y j)) ρ := by
  have hκ := rate_nonneg hJ0
  have hv : Tame (rate J) (vacuum J h) := tame_vacuum hJ hJ0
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
      Tame (rate J) (shell J h fun y => dot u (y i)) :=
    tame_shell_of_abs_le hJ hJ0 (hc u i) (hr hv i) (fun r => abs_nonneg _) (hd hu i)
  have h2 : Tame (rate J) (shell J h fun y => dot u (y i) * dot w (y j)) :=
    tame_shell_of_abs_le (g := fun r => |r i| * |r j|) hJ hJ0 ((hc u i).mul (hc w j))
      (by simpa only [mul_assoc] using hr (hr hv j) i) (fun r => by positivity) fun r σ => by
        rw [abs_mul]
        exact mul_le_mul (hd hu i r σ) (hd hw j r σ) (abs_nonneg _) (abs_nonneg _)
  refine le_of_tendsto_of_tendsto
    ((tendsto_peak hρ hκ hv shell_abs).mul ((tendsto_peak hρ hκ h2 shell_abs).sub
      (tendsto_peak hρ hκ (tame_openPath hJ hJ0 i j) (openPath_abs i j))))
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
  have h := peak_covariance_le (h := h) hJ hJ0 hρ i j hu hw hn
  rw [← sub_div, div_mul_div_comm, div_mul_div_comm]
  exact div_le_div_of_nonneg_right h (mul_self_nonneg _)

omit hJ hJ0

/-- The action of the unit spins. -/
def energyOf (J : V → V → ℝ) (h : V → SpinSpace N) (σ : V → Spin N) : ℝ :=
  action J h fun x => (σ x).val

omit [DecidableEq V] in
theorem continuous_energyOf : Continuous (energyOf J h) :=
  continuous_action.comp (continuous_pi fun x => continuous_subtypeVal.comp (continuous_apply x))

omit [Fintype V] [DecidableEq V] in
theorem joined_one (σ : V → Spin N) : joined (1, σ) = fun x => (σ x).val := by
  funext x
  simp [joined]

omit [DecidableEq V] in
theorem vacuum_one : vacuum J h 1 = LeeYang.partition (energyOf J h) := by
  simp only [vacuum, shell, radius_one, total, joined_one, one_mul]
  rfl

omit [DecidableEq V] in
theorem shell_one (f : (V → SpinSpace N) → ℝ) : shell J h f 1 =
    vacuum J h 1 * LeeYang.mean (energyOf J h) fun σ => f fun x => (σ x).val := by
  rw [vacuum_one, LeeYang.mean, mul_div_cancel₀ _ (LeeYang.partition_pos continuous_energyOf).ne']
  simp only [shell, radius_one, total, joined_one, one_mul]
  rfl

include hJ hJ0

/-- The covariance of two spins in arbitrary real fields,
continuity/real-wick.md, (1). -/
theorem covariance_le (i j : V) (u w : SpinSpace N) :
    |LeeYang.covariance (energyOf J h) (fun σ => ⟪u, (σ i).val⟫_ℝ) fun σ => ⟪w, (σ j).val⟫_ℝ| ≤
      ‖u‖ * ‖w‖ * openKernel J h i j := by
  have hZ : 0 < vacuum J h 1 := vacuum_pos fun _ => one_ne_zero
  have key (u w : SpinSpace N) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
      LeeYang.covariance (energyOf J h) (fun σ => ⟪u, (σ i).val⟫_ℝ) (fun σ => ⟪w, (σ j).val⟫_ℝ) ≤
        openKernel J h i j := by
    have hn {u : SpinSpace N} (hu : ‖u‖ = 1) : ∑ k, u k ^ 2 ≤ 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hu]
      norm_num
    have hdot (u y : SpinSpace N) : dot u y = ⟪u, y⟫_ℝ := by
      rw [PiLp.inner_apply]
      exact sum_congr rfl fun k _ => mul_comm _ _
    have h1 := shell_covariance_le (h := h) hJ hJ0 (ρ := 1) (fun _ => one_pos) i j (hn hu) (hn hw)
    simp only [shell_one, hdot] at h1
    have h2 : openPath J h i j 1 = vacuum J h 1 * openKernel J h i j :=
      (mul_div_cancel₀ _ hZ.ne').symm
    rw [h2] at h1
    rw [LeeYang.covariance, sub_le_comm]
    refine le_of_mul_le_mul_left ?_ (mul_pos hZ hZ)
    linarith
  have habs (u w : SpinSpace N) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
      |LeeYang.covariance (energyOf J h) (fun σ => ⟪u, (σ i).val⟫_ℝ) fun σ => ⟪w, (σ j).val⟫_ℝ| ≤
        openKernel J h i j := by
    refine abs_le'.mpr ⟨key u w hu hw, (key u (-w) hu (by rwa [norm_neg])).trans' (le_of_eq ?_)⟩
    simp only [LeeYang.covariance, LeeYang.mean, inner_neg_left, mul_neg, neg_mul, integral_neg]
    ring
  have hs (a b : ℝ) (u w : SpinSpace N) :
      LeeYang.covariance (energyOf J h) (fun σ => ⟪a • u, (σ i).val⟫_ℝ)
        (fun σ => ⟪b • w, (σ j).val⟫_ℝ) = a * b * LeeYang.covariance (energyOf J h)
          (fun σ => ⟪u, (σ i).val⟫_ℝ) (fun σ => ⟪w, (σ j).val⟫_ℝ) := by
    have e1 (a : ℝ) (f : (V → Spin N) → ℝ) :
        LeeYang.mean (energyOf J h) (fun σ => a * f σ) = a * LeeYang.mean (energyOf J h) f := by
      simp only [LeeYang.mean, mul_assoc, integral_const_mul, mul_div_assoc]
    have e2 (σ : V → Spin N) : a * ⟪u, (σ i).val⟫_ℝ * (b * ⟪w, (σ j).val⟫_ℝ) =
        a * b * (⟪u, (σ i).val⟫_ℝ * ⟪w, (σ j).val⟫_ℝ) := by ring
    simp only [LeeYang.covariance, real_inner_smul_left, e1, e2]
    ring
  rcases eq_or_ne u 0 with rfl | hu
  · have := hs 0 1 0 w
    simp only [zero_smul, one_smul, zero_mul] at this
    rw [this, abs_zero, norm_zero, zero_mul, zero_mul]
  rcases eq_or_ne w 0 with rfl | hw
  · have := hs 1 0 u 0
    simp only [zero_smul, one_smul, mul_zero, zero_mul] at this
    rw [this, abs_zero, norm_zero, mul_zero, zero_mul]
  have hu' := norm_pos_iff.mpr hu
  have hw' := norm_pos_iff.mpr hw
  have h1 := hs ‖u‖ ‖w‖ (‖u‖⁻¹ • u) (‖w‖⁻¹ • w)
  rw [smul_inv_smul₀ hu'.ne', smul_inv_smul₀ hw'.ne'] at h1
  rw [h1, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (habs _ _ (norm_smul_inv_norm hu) (norm_smul_inv_norm hw))
    (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
