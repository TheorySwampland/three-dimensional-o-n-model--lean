module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Quiet.Layer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Mixed.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Smooth.Result

/-! A cutoff at the scale `2 ^ n` is the Laplacian of a potential up to a window of small
response. The potential is a multiple of a larger cutoff, plus its variation, which is cut
to the annuli of all smaller scales and to a core. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Quiet

open Finset
open Duration (Window)
open Infrared (step scalarLaplace scalarLaplace_apply)
open Radial (rad lap mem_box_iff)
open Ratio (wave)
open Ratio.Far (half half_one half_le half_nonneg wave_apply)
open Triangle (blend blend_apply blend_support laplace_smul mass mass_eq)
open Triangle.Sector (piece piece_apply part sum_part annulus_scale)

/-- The lattice Laplacian as a linear map. -/
def laplaceMap : Window →ₗ[ℝ] Window where
  toFun := scalarLaplace
  map_add' := Energy.scalarLaplace_add
  map_smul' := laplace_smul

theorem laplaceMap_apply (f : Window) : laplaceMap f = scalarLaplace f := rfl

theorem blend_swap (p f : Window) (y : Site) :
    blend p f y = ∑ z ∈ f.support, f z * p (y - z) := by
  rw [blend_apply]
  refine sum_bij_ne_zero (fun x _ _ => y - x) (fun x _ hx => ?_) (fun a _ _ b _ _ hab => ?_)
    (fun z _ hz => ⟨y - z, ?_, ?_, sub_sub_cancel _ _⟩) fun x _ _ => ?_
  · exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hx)
  · exact sub_right_injective hab
  · exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hz)
  · rw [sub_sub_cancel, mul_comm]
    exact hz
  · rw [sub_sub_cancel, mul_comm]

theorem blend_abs (p f : Window) {c : ℝ} (hc : ∀ x, |p x| ≤ c) (y : Site) :
    |blend p f y| ≤ c * mass f := by
  rw [blend_swap, mass_eq, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hc _) (abs_nonneg _)

theorem blend_slope (p f : Window) {c : ℝ} (hc : ∀ x k, |p (x + step k) - p x| ≤ c) (y : Site)
    (k : Fin 3) : |blend p f (y + step k) - blend p f y| ≤ c * mass f := by
  rw [blend_swap, blend_swap, ← sum_sub_distrib, mass_eq, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [← mul_sub, abs_mul, mul_comm, show y + step k - z = y - z + step k by abel]
  exact mul_le_mul_of_nonneg_right (hc _ k) (abs_nonneg _)

theorem core_abs (n : ℕ) (x : Site) : |core n x| ≤ 1 / 2 := by
  rw [core_apply, abs_of_nonneg (half_nonneg n x)]
  exact half_le n x

theorem core_mass (n : ℕ) : mass (core n) ≤ 63 * 8 ^ n := by
  refine (Triangle.mass_le_box (core_support n) (core_abs n)).trans ?_
  push_cast
  have h1 : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have h2 : 2 * (2:ℝ) ^ (n + 1) + 1 ≤ 5 * 2 ^ n := by rw [pow_succ]; linarith
  have h3 := pow_le_pow_left₀ (by positivity) h2 3
  have h4 : (5 * (2:ℝ) ^ n) ^ 3 = 125 * 8 ^ n := by
    rw [mul_pow, ← pow_mul, mul_comm n, pow_mul]
    norm_num
  rw [h4] at h3
  have : (0:ℝ) < 8 ^ n := by positivity
  linarith

/-- The cut of a potential which is supported where the largest cutoff is one half. -/
theorem cut (φ : Window) {m J : ℕ} (hm : m ≤ J) (hφ : ∀ x ∈ φ.support, 2 * rad x ≤ 2 ^ J) :
    φ = (2 * φ 0) • core J + times (core m) (fun x => 2 * (φ x - φ 0)) +
      ∑ l ∈ Ico m J, ∑ t, times (piece l t) (fun x => 2 * (φ x - φ 0)) := by
  ext x
  have h1 : ∑ l ∈ Ico m J, ∑ t, piece l t x = half J x - half m x := by
    rw [← sum_Ico_sub (fun l => half l x) hm]
    refine sum_congr rfl fun l _ => ?_
    rw [← annulus_scale, ← sum_part]
    exact sum_congr rfl fun t _ => piece_apply l t x
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, times_apply,
    smul_eq_mul, core_apply, ← sum_mul]
  rw [h1]
  by_cases hx : x ∈ φ.support
  · rw [half_one (hφ x hx)]
    ring
  · rw [Finsupp.notMem_support_iff.mp hx]
    ring

theorem wave_core (J : ℕ) : wave J = scalarLaplace (core J) := by
  ext x
  rw [wave_apply, laplace_apply]
  rfl

theorem exists_split : ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ n m : ℕ, m ≤ n + (Λ + 3) →
    ∃ (c : ℝ) (u : Site → ℝ) (E : Window), |c| ≤ B ∧ Gentle B n u ∧
      E.support ⊆ box (2 ^ (n + Λ + 2)) ∧ (∀ x, |E x| ≤ C / (8 ^ Λ * 4 ^ n)) ∧
      ((4:ℝ) ^ n)⁻¹ • core n = c • wave (n + (Λ + 3)) + scalarLaplace (times (core m) u) +
        ∑ l ∈ Ico m (n + (Λ + 3)), ∑ t, scalarLaplace (times (piece l t) u) + E := by
  obtain ⟨A, hA, hs⟩ := Triangle.smooth
  obtain ⟨K, hK, ht⟩ := tame_half
  refine ⟨63 * A, by positivity, fun Λ => ⟨A * 4 ^ Λ + 2 * K * A * 4 ^ Λ + 1 + 126 * A,
    by positivity, fun n m hm => ?_⟩⟩
  obtain ⟨ψ, s1, s2, hm1, hm2⟩ := hs (2 ^ (n + Λ)) Nat.one_le_two_pow
  set σ : Window := Finsupp.single 0 1 - scalarLaplace ψ with hσ
  set H := core n with hH
  set φ : Window := ((4:ℝ) ^ n)⁻¹ • blend H ψ with hφ
  set E : Window := ((4:ℝ) ^ n)⁻¹ • blend H σ with hE
  have h4 : (0:ℝ) < 4 ^ n := by positivity
  have hψ : mass ψ ≤ A * 4 ^ Λ * 4 ^ n := by
    refine hm1.trans_eq ?_
    push_cast
    rw [← pow_mul, mul_comm (n + Λ), pow_mul, pow_add]
    norm_num
    ring
  have hψ0 : 0 ≤ mass ψ := Triangle.mass_nonneg ψ
  have hsup : 2 ^ (n + Λ) + 2 ^ (n + 1) ≤ 2 ^ (n + Λ + 2) := by
    have : 2 ^ n ≤ 2 ^ (n + Λ) := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
    rw [pow_succ 2 n, pow_add 2 (n + Λ) 2]
    omega
  have hEb (x : Site) : |E x| ≤ 63 * A / (8 ^ Λ * 4 ^ n) := by
    rw [hE, Finsupp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr h4), blend_apply]
    have h1 : |∑ z ∈ H.support, H z * σ (x - z)| ≤ mass H * (A / ((2 ^ (n + Λ) : ℕ) : ℝ) ^ 3) := by
      rw [mass_eq, sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hm2 _) (abs_nonneg _)
    have h2 := h1.trans (mul_le_mul_of_nonneg_right (core_mass n) (by positivity))
    have h3 : 63 * (8:ℝ) ^ n * (A / ((2 ^ (n + Λ) : ℕ) : ℝ) ^ 3) = 63 * A / 8 ^ Λ := by
      push_cast
      rw [← pow_mul, mul_comm (n + Λ), pow_mul, pow_add]
      norm_num
      field_simp
    rw [h3] at h2
    calc _ ≤ ((4:ℝ) ^ n)⁻¹ * (63 * A / 8 ^ Λ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by field_simp
  have hL : scalarLaplace φ = ((4:ℝ) ^ n)⁻¹ • H - E := by
    rw [hφ, laplace_smul, ← Triangle.sub_blend, hE, ← smul_sub]
  have hφs (x : Site) (hx : x ∈ φ.support) : 2 * rad x ≤ 2 ^ (n + (Λ + 3)) := by
    have h1 := mem_box_iff.mp (blend_support (core_support n) s1 (Finsupp.support_smul hx))
    have h2 : 2 ^ (n + (Λ + 3)) = 2 * 2 ^ (n + Λ + 2) := by
      rw [show n + (Λ + 3) = (n + Λ + 2) + 1 by ring, pow_succ, mul_comm]
    omega
  have hc := cut φ hm hφs
  have hφ0 (x : Site) : |φ x| ≤ A * 4 ^ Λ / 2 := by
    rw [hφ, Finsupp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr h4),
      inv_mul_le_iff₀ h4]
    refine (blend_abs H ψ (core_abs n) x).trans ?_
    linarith
  refine ⟨2 * φ 0, fun x => 2 * (φ x - φ 0), E, ?_, ⟨by simp, fun x k => ?_, fun x => ?_⟩, ?_, hEb, ?_⟩
  · rw [abs_mul, abs_two]
    have := hφ0 0
    have : 0 ≤ 2 * K * A * 4 ^ Λ := by positivity
    linarith
  · have h1 : 2 * (φ (x + step k) - φ 0) - 2 * (φ x - φ 0) =
        2 * ((4:ℝ) ^ n)⁻¹ * (blend H ψ (x + step k) - blend H ψ x) := by
      rw [hφ]
      simp only [Finsupp.smul_apply, smul_eq_mul]
      ring
    rw [h1, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * (4 ^ n)⁻¹)]
    have h2 := blend_slope H ψ (fun x k => (ht n x).2.1 k) x k
    calc _ ≤ 2 * ((4:ℝ) ^ n)⁻¹ * (K / 2 ^ n * (A * 4 ^ Λ * 4 ^ n)) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hψ (by positivity)))
            (by positivity)
      _ = 2 * K * A * 4 ^ Λ / 2 ^ n := by field_simp
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ A * 4 ^ Λ := by positivity
          linarith
  · have h1 : lap (fun x => 2 * (φ x - φ 0)) x = 2 * scalarLaplace φ x := by
      rw [scalarLaplace_apply, lap, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [h1, hL, abs_mul, abs_two, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    have h2 : |((4:ℝ) ^ n)⁻¹ * H x| ≤ 1 / 2 / 4 ^ n := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr h4), div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (core_abs n x) (by positivity)
    have h3 : |E x| ≤ 63 * A / 4 ^ n := by
      refine (hEb x).trans (div_le_div_of_nonneg_left (by positivity) h4 ?_)
      exact le_mul_of_one_le_left h4.le (one_le_pow₀ (by norm_num))
    calc _ ≤ 2 * (1 / 2 / 4 ^ n + 63 * A / 4 ^ n) :=
          mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h2 h3)) two_pos.le
      _ = (1 + 126 * A) / 4 ^ n := by field_simp; ring
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ A * 4 ^ Λ + 2 * K * A * 4 ^ Λ := by positivity
          linarith
  · intro x hx
    have h1 := mem_box_iff.mp (blend_support (core_support n) s2 (Finsupp.support_smul hx))
    exact mem_box_iff.mpr (h1.trans hsup)
  · have h1 : ((4:ℝ) ^ n)⁻¹ • H = scalarLaplace φ + E := by rw [hL, sub_add_cancel]
    rw [h1]
    congr 1
    have h2 := congrArg laplaceMap hc
    simp only [map_add, map_smul, map_sum, laplaceMap_apply, ← wave_core] at h2
    exact h2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Quiet
end
