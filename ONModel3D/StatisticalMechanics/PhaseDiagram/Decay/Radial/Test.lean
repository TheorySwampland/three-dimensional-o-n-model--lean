module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Shell

/-! The inserted kernel against a test function whose first norm on the
shells is concentrated at one scale, arrival/radial.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial

open Infrared (step)

variable {G : Site → ℝ}

theorem abs_tsum_le {ι : Type*} {f : ι → ℝ} (hf : Summable fun x => |f x|) :
    |∑' x, f x| ≤ ∑' x, |f x| := by
  simpa only [Real.norm_eq_abs] using
    norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using hf)

/-- The error `T i` of the kernel. -/
def defect (G : Site → ℝ) : ℕ → ℝ := transfer 3 (scaled G) (excess G)

namespace Kernel

theorem le_axis (h : Kernel G) (x : Site) : G x ≤ G (axis 0) :=
  (h.dominated x).trans (h.axial (Nat.zero_le _))

theorem abs_sub_le_axis (h : Kernel G) (x y : Site) : |G x - G y| ≤ G (axis 0) :=
  abs_sub_le_iff.mpr ⟨by linarith [h.le_axis x, h.nonneg y], by linarith [h.le_axis y, h.nonneg x]⟩

theorem value (h : Kernel G) : ∃ C, 0 ≤ C ∧ ∀ x, |G x| ≤ C / (1 + rad x) := by
  obtain ⟨C,hC⟩ := h.infrared
  refine ⟨|C|,abs_nonneg _,fun x => ?_⟩
  rw [abs_of_nonneg (h.nonneg x)]
  exact (hC x).trans (div_le_div_of_nonneg_right (le_abs_self C) (by positivity))

theorem difference (h : Kernel G) : ∃ C, 0 ≤ C ∧ ∀ x k,
    |G (x + step k) - G x| ≤ C / (1 + rad x : ℝ)^2 := by
  obtain ⟨A,hA0,hA⟩ := h.value
  obtain ⟨B,hB⟩ := h.slope
  have hg := h.axial_pos 0
  refine ⟨4 * |B| * A + 81 * G (axis 0),by positivity,fun x k => ?_⟩
  have hr : (0:ℝ) < 1 + rad x := by positivity
  rw [le_div_iff₀ (by positivity)]
  by_cases h8 : 8 ≤ rad x
  · have h8' : (8:ℝ) ≤ rad x := by exact_mod_cast h8
    have h1 : G (axis (rad x / 2)) ≤ 2 * A / (1 + rad x) := by
      refine (le_abs_self _).trans ((hA _).trans ?_)
      rw [rad_axis, div_le_div_iff₀ (by positivity) hr]
      have h2 : (rad x : ℝ) ≤ 2 * (rad x / 2 : ℕ) + 1 := by
        exact_mod_cast (by omega : rad x ≤ 2 * (rad x / 2) + 1)
      nlinarith
    have h3 : B / rad x ≤ 2 * |B| / (1 + rad x) := by
      rw [div_le_div_iff₀ (by linarith) hr]
      nlinarith [le_abs_self B, abs_nonneg B, mul_nonneg (abs_nonneg B) (by linarith : (0:ℝ) ≤ rad x - 1),
        mul_le_mul_of_nonneg_right (le_abs_self B) hr.le]
    calc |G (x + step k) - G x| * (1 + rad x)^2
        ≤ (2 * |B| / (1 + rad x) * (2 * A / (1 + rad x))) * (1 + rad x)^2 := by
          refine mul_le_mul_of_nonneg_right ((hB x k h8).trans ?_) (by positivity)
          exact mul_le_mul h3 h1 (h.nonneg _) (by positivity)
      _ = 4 * |B| * A := by field_simp; ring
      _ ≤ _ := by linarith
  · have h8' : (1 + rad x : ℝ) ≤ 9 := by
      have : rad x ≤ 8 := by omega
      have : (rad x : ℝ) ≤ 8 := by exact_mod_cast this
      linarith
    have h1 : (1 + rad x : ℝ)^2 ≤ 81 := by nlinarith
    have h2 := mul_le_mul (h.abs_sub_le_axis (x + step k) x) h1 (by positivity) hg.le
    have h3 : 0 ≤ 4 * |B| * A := by positivity
    linarith

theorem lap_shell (h : Kernel G) : ∃ C, 0 < C ∧ ∀ n, ∀ x ∈ shell n,
    |lap G x| ≤ C / 8^n * Real.sqrt (scaled G (n-3) * excess G n) := by
  let m := min (scaled G 0) (min (scaled G 1) (scaled G 2))
  have hm : 0 < m := lt_min (h.scaled_pos 0) (lt_min (h.scaled_pos 1) (h.scaled_pos 2))
  have hg := h.axial_pos 0
  have hc : 0 < 6 * G (axis 0) * 8^5 / Real.sqrt m := by positivity
  refine ⟨3 + 6 * G (axis 0) * 8^5 / Real.sqrt m,by positivity,fun n x hx => ?_⟩
  obtain ⟨hx1,-⟩ := mem_shell.mp hx
  by_cases hn : 6 ≤ n
  · have h3 : 2^n = 8 * 2^(n-3) := by
      rw [show 8 = 2^3 by norm_num, ← pow_add]
      congr 1
      omega
    have hp := three_le_pow hn
    have hr : 2^(n-3) ≤ rad x - 1 := by omega
    have hd := h.inserted_axial _ _ hp hr
    have hd0 := h.inserted_nonneg _ hp
    have hs : lap G x ^ 2 ≤ (3 / 8^n)^2 * (scaled G (n-3) * excess G n) := by
      calc lap G x ^ 2 ≤ lap (lap G) (axis (2^(n-3))) * G (axis (2^(n-3))) :=
            (h.cross x (by omega)).trans (mul_le_mul hd (h.axial hr) (h.nonneg _) hd0)
        _ ≤ (3 / 8^n)^2 * (scaled G (n-3) * (32^n * lap (lap G) (axis (2^(n-3))))) := by
            have h8 : (8:ℝ)^n = 8 * 2^(n-3) * 4^n := by
              rw [show (8:ℝ) = 2 * 4 by norm_num, mul_pow, show (2:ℝ)^n = 8 * 2^(n-3) by exact_mod_cast h3]
              norm_num
            have h32 : (32:ℝ)^n = 8^n * 4^n := by rw [← mul_pow]; norm_num
            have hq : (0:ℝ) < 2^(n-3) := by positivity
            have h4 : (0:ℝ) < 4^n := by positivity
            rw [scaled, h32, h8]
            have := mul_nonneg hd0 (h.nonneg (axis (2^(n-3))))
            field_simp
            nlinarith
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (h.scaled_pos _).le)
              (by positivity)
            rw [excess_large hn]
            have : (0:ℝ) ≤ ((4:ℝ)^n)⁻¹ := by positivity
            linarith
    refine (Real.abs_le_sqrt hs).trans ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
      (Real.sqrt_nonneg _)
    linarith
  · have h1 : |lap G x| ≤ 6 * G (axis 0) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ => (abs_add_le _ _).trans
        (add_le_add (h.abs_sub_le_axis _ _) (h.abs_sub_le_axis _ _))).trans_eq ?_
      simp
      ring
    have h2 : Real.sqrt m ≤ Real.sqrt (scaled G (n-3) * excess G n) := by
      refine Real.sqrt_le_sqrt ?_
      rw [excess_small (by omega), mul_one]
      have : n - 3 = 0 ∨ n - 3 = 1 ∨ n - 3 = 2 := by omega
      rcases this with he | he | he <;> rw [he]
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    have h3 : (8:ℝ)^n ≤ 8^5 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
    calc |lap G x| ≤ 6 * G (axis 0) := h1
      _ = (6 * G (axis 0) * 8^5 / Real.sqrt m) / 8^5 * Real.sqrt m := by field_simp
      _ ≤ _ := by
        refine mul_le_mul (div_le_div₀ (by positivity) (by linarith) (by positivity) h3) h2 hs.le
          (by positivity)

theorem mean_bound (h : Kernel G) : ∃ C, ∀ n,
    |Real.sqrt (scaled G (n-3) * excess G n)| ≤ C := by
  obtain ⟨A,hA⟩ := h.scaled_bound
  obtain ⟨E,hE⟩ := h.excess_bound
  refine ⟨Real.sqrt (A*E),fun n => ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (mul_le_mul (hA _) (hE _) (h.excess_pos _).le
    ((h.scaled_pos 0).le.trans (hA 0)))

/-- The pairing with the inserted kernel is bounded by the error at the scale
of the test function. -/
theorem test (h : Kernel G) : ∃ C, 0 < C ∧ ∀ (i : ℕ) (u : Site → ℝ) (K : ℝ), u 0 = 0 →
    (∀ n, ∑ x ∈ shell n, |u x| ≤ K * 8^n * (1/2)^Nat.dist n i) →
    (Summable fun x => lap G x * u x) ∧ |∑' x, lap G x * u x| ≤ C * K * defect G i := by
  obtain ⟨C,hC,hl⟩ := h.lap_shell
  obtain ⟨B,hB⟩ := h.mean_bound
  refine ⟨C,hC,fun i u K h0 hu => ?_⟩
  have hs := (summable_average (ρ := 1/2) (by norm_num) (by norm_num) hB i).mul_left (C*K)
  have hf := shell_sum (f := fun x => |lap G x * u x|) (fun x => abs_nonneg _) (by simp [h0]) hs
    fun n => by
      calc ∑ x ∈ shell n, |lap G x * u x|
          ≤ ∑ x ∈ shell n, C / 8^n * Real.sqrt (scaled G (n-3) * excess G n) * |u x| := by
            refine Finset.sum_le_sum fun x hx => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hl n x hx) (abs_nonneg _)
        _ ≤ C / 8^n * Real.sqrt (scaled G (n-3) * excess G n) *
              (K * 8^n * (1/2)^Nat.dist n i) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hu n) (by positivity)
        _ = _ := by
            have : (8:ℝ)^n ≠ 0 := by positivity
            field_simp
  refine ⟨hf.1.of_abs,(abs_tsum_le hf.1).trans (hf.2.trans_eq ?_)⟩
  rw [tsum_mul_left]
  rfl

theorem defect_lower (h : Kernel G) : ∃ c, 0 < c ∧ ∀ i, c * (1/2)^i ≤ defect G i := by
  obtain ⟨B,hB⟩ := h.mean_bound
  refine ⟨Real.sqrt (scaled G 0 * excess G 0),
    Real.sqrt_pos.mpr (mul_pos (h.scaled_pos 0) (h.excess_pos 0)),fun i => ?_⟩
  have := le_average (ρ := 1/2) (by norm_num) (by norm_num) (fun n => Real.sqrt_nonneg _) hB 0 i
  refine le_trans (le_of_eq ?_) this
  simp [Nat.dist, mul_comm]

end Kernel

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial
end
