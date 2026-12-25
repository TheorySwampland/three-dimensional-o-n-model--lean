module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Sector.Partition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Newton
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.TileDerivativeBasic

/-! Functions on the lattice that vary on the scale `2 ^ l`: the cutoffs and the pieces of
the annuli, and their products with a function of small differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Quiet

open Finset
open Infrared (step)
open Radial (rad lap)
open Ratio.Far (half)
open Triangle.Sector (scale piece test abs_lap_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (exists_test_lipschitz_bound)

/-- Bounds on the values, the first differences and the lattice Laplacian. -/
def Tame (K : ℝ) (l : ℕ) (f : Site → ℝ) : Prop :=
  ∀ x, |f x| ≤ K ∧ (∀ k, |f (x + step k) - f x| ≤ K / 2 ^ l) ∧ |lap f x| ≤ K / 4 ^ l

theorem Tame.mono {K K' : ℝ} {l : ℕ} {f : Site → ℝ} (h : Tame K l f) (hK : K ≤ K') : Tame K' l f :=
  fun x => ⟨(h x).1.trans hK,
    fun k => ((h x).2.1 k).trans (div_le_div_of_nonneg_right hK (by positivity)),
    (h x).2.2.trans (div_le_div_of_nonneg_right hK (by positivity))⟩

theorem scale_step (l : ℕ) (x : Site) (k : Fin 3) : ‖scale l (x + step k) - scale l x‖ ≤ (2 ^ l)⁻¹ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
  rw [Pi.sub_apply, scale, scale, ← sub_div, Pi.add_apply, Int.cast_add, add_sub_cancel_left,
    norm_div, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2 ^ l), div_eq_mul_inv]
  refine mul_le_of_le_one_left (by positivity) ?_
  by_cases hm : m = k
  · subst hm
    simp [step]
  · simp [step, hm]

/-- A scaled test function. -/
theorem tame_test (f : SchwartzMap (QFTInfra.Foundation.Point 2) ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ l, Tame K l fun x => f (scale l x) := by
  obtain ⟨A, hA, hf⟩ := exists_test_lipschitz_bound f
  have h0 : 0 ≤ SchwartzMap.seminorm ℝ 0 0 f := apply_nonneg _ _
  have h1 := QuantumFieldTheory.SpinField.OrderedPhase.Flat.curvature_nonneg f
  refine ⟨SchwartzMap.seminorm ℝ 0 0 f + A + 3 *
    QuantumFieldTheory.SpinField.OrderedPhase.Flat.curvature f, by positivity,
    fun l x => ⟨?_, fun k => ?_, ?_⟩⟩
  · refine (SchwartzMap.norm_le_seminorm ℝ f (scale l x)).trans ?_
    linarith
  · refine (hf _ _).trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul (by linarith) (scale_step l x k) (norm_nonneg _) (by positivity)
  · refine (abs_lap_le f l x).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith

theorem tame_piece : ∃ K : ℝ, 0 ≤ K ∧ ∀ l s, Tame K l (piece l s) := by
  choose K hK h using fun s => tame_test (test s)
  exact ⟨∑ s, K s, sum_nonneg fun s _ => hK s, fun l s =>
    (h s l).mono (single_le_sum (f := K) (fun s _ => hK s) (mem_univ s))⟩

theorem tame_half : ∃ K : ℝ, 0 ≤ K ∧ ∀ l, Tame K l (half l) := by
  obtain ⟨K, hK, h⟩ := tame_test Ratio.bump
  refine ⟨K, hK, fun l => ?_⟩
  have he : half l = fun x => Ratio.bump (scale l x) := funext fun x => by
    rw [half, Ratio.cutoff_eq]
    rfl
  rw [he]
  exact h l

/-- The product rule. -/
theorem lap_mul (f u : Site → ℝ) (x : Site) : lap (fun y => f y * u y) x =
    f x * lap u x + u x * lap f x - ∑ k : Fin 3, ((f (x + step k) - f x) * (u (x + step k) - u x) +
      (f (x - step k) - f x) * (u (x - step k) - u x)) := by
  simp only [lap, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

theorem Tame.back {K : ℝ} {l : ℕ} {f : Site → ℝ} (h : Tame K l f) (x : Site) (k : Fin 3) :
    |f (x - step k) - f x| ≤ K / 2 ^ l := by
  have := (h (x - step k)).2.1 k
  rwa [sub_add_cancel, abs_sub_comm] at this

/-- The product with a function of comparable size at one site. -/
theorem Tame.mul {K U : ℝ} {l : ℕ} {f u : Site → ℝ} (h : Tame K l f) (x : Site) (hU : 0 ≤ U)
    (h0 : |u x| ≤ U) (h1 : ∀ k, |u (x + step k) - u x| ≤ U / 2 ^ l)
    (h2 : ∀ k, |u (x - step k) - u x| ≤ U / 2 ^ l) (h3 : |lap u x| ≤ U / 4 ^ l) :
    |lap (fun y => f y * u y) x| ≤ 8 * (K * U) / 4 ^ l := by
  obtain ⟨g0, g1, g2⟩ := h x
  have hK : 0 ≤ K := (abs_nonneg _).trans g0
  have e : K / 2 ^ l * (U / 2 ^ l) = K * U / 4 ^ l := by
    rw [show (4:ℝ) ^ l = 2 ^ l * 2 ^ l by rw [← mul_pow]; norm_num]
    field_simp
  have a1 : |f x * lap u x| ≤ K * U / 4 ^ l := by
    rw [abs_mul, mul_div_assoc]
    exact mul_le_mul g0 h3 (abs_nonneg _) hK
  have a2 : |u x * lap f x| ≤ K * U / 4 ^ l := by
    rw [abs_mul, mul_comm K, mul_div_assoc]
    exact mul_le_mul h0 g2 (abs_nonneg _) hU
  have a3 : |∑ k : Fin 3, ((f (x + step k) - f x) * (u (x + step k) - u x) +
      (f (x - step k) - f x) * (u (x - step k) - u x))| ≤ 6 * (K * U / 4 ^ l) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => (abs_add_le _ _).trans
      (add_le_add ((abs_mul _ _).trans_le (mul_le_mul (g1 k) (h1 k) (abs_nonneg _)
        (by positivity))) ((abs_mul _ _).trans_le (mul_le_mul (h.back x k) (h2 k) (abs_nonneg _)
        (by positivity))))).trans_eq ?_)
    rw [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [lap_mul]
  have b1 := abs_le.mp a1
  have b2 := abs_le.mp a2
  have b3 := abs_le.mp a3
  rw [mul_div_assoc]
  exact abs_le.mpr ⟨by linarith [b1.1, b2.1, b3.2], by linarith [b1.2, b2.2, b3.1]⟩

theorem shift_nat {f : Site → ℝ} {δ : ℝ} (hf : ∀ x k, |f (x + step k) - f x| ≤ δ) (x : Site)
    (k : Fin 3) (n : ℕ) : |f (x + n • step k) - f x| ≤ n * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := abs_sub_le (f (x + (n + 1) • step k)) (f (x + n • step k)) (f x)
    have h2 := hf (x + n • step k) k
    rw [add_assoc, ← succ_nsmul] at h2
    push_cast
    linarith

theorem shift_int {f : Site → ℝ} {δ : ℝ} (hf : ∀ x k, |f (x + step k) - f x| ≤ δ) (x : Site)
    (k : Fin 3) (n : ℤ) : |f (x + n • step k) - f x| ≤ n.natAbs * δ := by
  rcases Int.natAbs_eq n with h | h
  · conv_lhs => rw [h, natCast_zsmul]
    exact shift_nat hf x k _
  · have := shift_nat hf (x + n • step k) k n.natAbs
    rw [← natCast_zsmul, add_assoc, ← add_smul] at this
    rw [show n + (n.natAbs : ℤ) = 0 by omega, zero_smul, add_zero, abs_sub_comm] at this
    exact this

/-- The change of a function along a path of nearest neighbours. -/
theorem shift_le {f : Site → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hf : ∀ x k, |f (x + step k) - f x| ≤ δ)
    (x : Site) : |f x - f 0| ≤ 3 * rad x * δ := by
  have hx : x = 0 + x 0 • step 0 + x 1 • step 1 + x 2 • step 2 := by
    ext m
    fin_cases m <;> simp [step]
  have h0 := shift_int hf 0 0 (x 0)
  have h1 := shift_int hf (0 + x 0 • step 0) 1 (x 1)
  have h2 := shift_int hf (0 + x 0 • step 0 + x 1 • step 1) 2 (x 2)
  rw [← hx] at h2
  have hr (k : Fin 3) : ((x k).natAbs : ℝ) * δ ≤ rad x * δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Radial.natAbs_le_rad x k) hδ
  have h3 := abs_sub_le (f x) (f (0 + x 0 • step 0 + x 1 • step 1)) (f 0)
  have h4 := abs_sub_le (f (0 + x 0 • step 0 + x 1 • step 1)) (f (0 + x 0 • step 0)) (f 0)
  linarith [hr 0, hr 1, hr 2]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Quiet
end
