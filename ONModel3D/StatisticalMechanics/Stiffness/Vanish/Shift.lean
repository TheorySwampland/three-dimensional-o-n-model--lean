module

public import ONModel3D.StatisticalMechanics.Stiffness.Vanish.Average
public import ONModel3D.StatisticalMechanics.Stiffness.Vanish.Layer

/-! If the plane sums of a kernel at height `t` are `o(1/t)`, then the local
averages of its symbol at scale `1/n` change by `o(n L)` when the center moves
by `L` in the normal direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Vanish

open Filter Ward
open scoped Topology

variable {K : Site → ℝ} {F : Momentum → ℂ} {i : Fin 3} {b : ℕ → ℝ} {n : ℕ} {a : Site → ℝ}

theorem norm_wave_sub_le (k : Momentum) (L : ℝ) (x : Site) :
    ‖wave x (k + Pi.single i L) - wave x k‖ ≤ |L| * |(x i : ℝ)| := by
  have h : ∑ j, (k + Pi.single i L : Momentum) j * (x j : ℝ) = ∑ j, k j * (x j : ℝ) + L * x i := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [Fintype.sum_eq_single (f := fun j => (Pi.single i L : Momentum) j * (x j : ℝ)) i
      fun j hj => by rw [Pi.single_eq_of_ne hj, zero_mul], Pi.single_eq_same]
  have he : wave x (k + Pi.single i L) - wave x k =
      wave x k * (Complex.exp (Complex.I * (L * x i : ℝ)) - 1) := by
    rw [mul_sub_one, wave, wave, ← Complex.exp_add, h, Complex.ofReal_add, mul_add]
  rw [he, norm_mul, norm_wave, one_mul, ← abs_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem norm_average_shift_le (hF : HasSymbol K 0 F) (hK : IsLayered K i b)
    (ha : IsWeight n a) (k : Momentum) (L : ℝ) :
    ‖average n a (k + Pi.single i L) F - average n a k F‖ ≤
      |L| * (2 * ∑ t ∈ Finset.range (2 * n + 1), t * b t) := by
  rw [average_eq hF.1, average_eq hF.1, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← mul_sub, ← sub_mul, coefficient_symbol hF]
  refine le_trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _)) ?_
  refine le_trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_)
    (sum_mul_le ha (g := fun u => |L| * (|K u| * |(u i : ℝ)|)) (fun u => by positivity)
      fun s hs => ?_)
  · have hw := norm_wave_sub_le (i := i) k L (x - y)
    have hs : |(((x - y) i : ℤ) : ℝ)| = |(((y - x) i : ℤ) : ℝ)| := by
      rw [← abs_neg]
      congr 1
      simp
    rw [hs] at hw
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha.nonneg x) (ha.nonneg y))]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ha.nonneg x) (ha.nonneg y))
    refine (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans_eq ?_
    ring
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hK.moment s fun x hx => hs x hx i) (abs_nonneg L)

/-- The change of the averages is small uniformly in the center and the shift. -/
theorem eventually_average_shift (hF : HasSymbol K 0 F) (hK : IsLayered K i b)
    (hb : Tendsto (fun t : ℕ => t * b t) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ a, IsWeight n a → ∀ (k : Momentum) (L : ℝ),
      ‖average n a (k + Pi.single i L) F - average n a k F‖ ≤ η * (n * |L|) := by
  filter_upwards [eventually_moment hb hη] with n hn a ha k L
  refine (norm_average_shift_le hF hK ha k L).trans ?_
  exact (mul_le_mul_of_nonneg_left hn (abs_nonneg L)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Vanish
end
