module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Region
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Regular
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Shell

/-! Uniform normalization of both endpoints in `temperature/window.md`
(1). A single positive relative growth power of the ordinary critical
box sum suffices. We keep all finite couplings below their critical
values, without a lower cutoff on the weakened edges. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Endpoint

open StatisticalMechanics.PhaseDiagram Exclusion NonGaussian
open NonGaussian.Bridge.Chain (variance spread variance_nonneg)
open NonGaussian.Threshold (betaChi_pos free_at_chi boxSum_mono boxSum_pos axial_lower_of_half)

local notation "ν" => XY.freeState betaChi

/-- A fixed dilation leaves at least half of the susceptibility outside
the initial box. The dilation is also large enough for all differences
of points in a magnetic window. -/
theorem box_bound {p C : ℝ} (hp : 0 < p)
    (hreg : ∀ R, Charge.Regular (boxSum ν) p C R) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℕ, 1 ≤ r →
      boxSum ν (6 * r) ≤ D * (r : ℝ) ^ 3 * Critical.Drop.axial ν r := by
  obtain ⟨L, _, hL⟩ := Charge.exists_dilation hp C
  let N := max L 6
  have hN : 6 ≤ N := le_max_right _ _
  have hN' : 0 < N := by omega
  have hpow : 2 * C ≤ (N : ℝ) ^ p :=
    hL.trans (Real.rpow_le_rpow (Nat.cast_nonneg L)
      (Nat.cast_le.mpr (le_max_left _ _)) hp.le)
  refine ⟨54 * (N : ℝ) ^ 3, by positivity, fun r hr => ?_⟩
  have hrN := Nat.le_mul_of_pos_left r hN'
  have hhalf : boxSum ν r ≤ boxSum ν (N * r) / 2 := by
    refine (hreg _ _ hr hrN).trans ?_
    rw [Nat.cast_mul, mul_comm (N : ℝ), div_mul_cancel_left₀ (by positivity),
      Real.inv_rpow (by positivity)]
    have hc : C * ((N : ℝ) ^ p)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
      exact hpow
    exact (mul_le_mul_of_nonneg_right hc (boxSum_pos free_at_chi _).le).trans_eq (by ring)
  have h := axial_lower_of_half free_at_chi (by positivity) hrN hhalf
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), Nat.cast_mul, mul_pow] at h
  apply (boxSum_mono free_at_chi (Nat.mul_le_mul_right r hN)).trans
  change _ ≤ _ * _ * NonGaussian.Threshold.axial ν r
  linarith only [h]

variable {Λ : Finset Site} {n : ℕ} {t : ℝ}

/-- Restrict a profile sum to the actual sites in the window. -/
private theorem sum_profile (t : ℝ) (n : ℕ) (f : ↥Λ → ℝ) :
    (∑ x, profile Λ t n x * f x) =
      (∑ x ∈ (sites t n).subtype (fun y => y ∈ Λ), f x) / unit t n := by
  rw [← Finset.sum_subset (Finset.subset_univ ((sites t n).subtype (fun y => y ∈ Λ))),
    Finset.sum_div]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [profile, ite_eq_left (Finset.mem_subtype.mp hx), inv_mul_eq_div]
  · intro x _ hx
    rw [profile, ite_eq_right (mt Finset.mem_subtype.mpr hx), zero_mul]

local notation "critical" => Bridge.freeGraph betaChi_pos.le Λ

/-- The graph may be weakened arbitrarily on its internal bonds. -/
theorem variance_le_box
    (g : Bridge.Graph ↥Λ ↥(XY.Current.internalBonds Λ))
    (he : g.charge = (critical).charge) (hJ : g.coupling ≤ (critical).coupling)
    (hsteps : 2 ≤ ⌊t * (n : ℝ)⌋₊) :
    variance g (profile Λ t n) 1 ≤
      (7 * (⌊t * (n : ℝ)⌋₊ : ℝ)) ^ 3 * boxSum ν (6 * ⌊t * (n : ℝ)⌋₊) / unit t n ^ 2 := by
  let r := ⌊t * (n : ℝ)⌋₊
  let D := (sites t n).subtype (fun y => y ∈ Λ)
  have hr : (2 : ℝ) ≤ r := by exact_mod_cast hsteps
  have hr' : t * n < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hx (x : ↥Λ) (h : x ∈ D) : ‖x.val‖ ≤ 3 * (r : ℝ) := by
    have hl := (mem_sites.mp (Finset.mem_subtype.mp h)).2
    linarith
  have hd : (D.card : ℝ) ≤ (7 * (r : ℝ)) ^ 3 := by
    have hs : D.card ≤ (box (3 * r)).card := by
      refine Finset.card_le_card_of_injOn Subtype.val (fun x h => Critical.mem_box_norm.mpr ?_)
        Subtype.val_injective.injOn
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hx x h
    refine (Nat.cast_le.mpr hs).trans ?_
    rw [Pressure.box_card]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hrow (x : ↥Λ) (hx' : x ∈ D) : ∑ y ∈ D, Bridge.response g 1 x y ≤ boxSum ν (6 * r) := by
    refine le_trans (Finset.sum_le_sum ?_)
      (Bridge.sum_response_le free_at_chi le_rfl x (s := D) (R := 6 * r) ?_)
    · intro y _
      rw [Bridge.response_one, Bridge.response_one, he, XY.fourier_eq, XY.fourier_eq]
      exact XY.comparison _ g.nonneg hJ 1 _ 1
    · intro y hy
      rw [Critical.mem_box_norm, Nat.cast_mul, Nat.cast_ofNat]
      exact (norm_sub_le _ _).trans (by linarith only [hx x hx', hx y hy])
  rw [variance, sum_profile]
  simp_rw [spread, sum_profile]
  rw [← Finset.sum_div, div_div, ← sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  refine (Finset.sum_le_card_nsmul _ _ _ hrow).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hd (boxSum_pos free_at_chi _).le

/-- The same eighth-moment constant applies to every endpoint scale,
every sufficiently large containing volume and every weakening. -/
theorem uniform_eighth {p C : ℝ} (hp : 0 < p)
    (hreg : ∀ R, Charge.Regular (boxSum ν) p C R) :
    ∃ M : ℝ, 0 < M ∧ ∀ (Λ : Finset Site)
      (g : Bridge.Graph ↥Λ ↥(XY.Current.internalBonds Λ)),
      g.charge = (Bridge.freeGraph betaChi_pos.le Λ).charge →
      g.coupling ≤ (Bridge.freeGraph betaChi_pos.le Λ).coupling →
      ∀ t : ℝ, ∀ n : ℕ, 0 < t → 2 ≤ ⌊t * (n : ℝ)⌋₊ → sites t n ⊆ Λ →
      eighth (spin Λ) (angles g) t n ≤ M := by
  obtain ⟨D, hD, hbox⟩ := box_bound hp hreg
  refine ⟨24 * (7 ^ 3 * D) ^ 4, by positivity, fun Λ g he hJ t n ht hs hi => ?_⟩
  have hn : 0 < n := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hs
  let r := ⌊t * (n : ℝ)⌋₊
  have hr : 1 ≤ r := le_trans (by decide) hs
  have hu := unit_pos ht hn
  have ha := free_axial_pos betaChi_pos r
  have hlen : (r : ℝ) ≤ t * n := Nat.floor_le (by positivity)
  refine (eighth_le g hi ht hn).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (variance_nonneg g (profile_nonneg Λ ht hn) 1) ?_ 4) (by norm_num))
  refine (variance_le_box g he hJ hs).trans ((div_le_iff₀ (pow_pos hu 2)).mpr ?_)
  rw [unit, mul_pow _ (Real.sqrt _) 2, Real.sq_sqrt ha.le]
  calc
    _ ≤ (7 * (r : ℝ)) ^ 3 * (D * (r : ℝ) ^ 3 * Critical.Drop.axial ν r) :=
      mul_le_mul_of_nonneg_left (hbox r hr) (by positivity)
    _ = 7 ^ 3 * D * (((r : ℝ) ^ 3) ^ 2 * Critical.Drop.axial ν r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity)
          (pow_le_pow_left₀ (Nat.cast_nonneg r) hlen 3) 2) ha.le) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Endpoint
