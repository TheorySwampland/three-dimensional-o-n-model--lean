module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.PeakFunction

/-! Trigonometric polynomials on a cube of angles. Powers of one squared
polynomial concentrate at any interior point, so an integrable function is
read there from its Fourier coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward

open Filter MeasureTheory
open scoped ComplexConjugate Topology

variable {d : ℕ}

/-- The cube of angles between `-π` and `π`. -/
def cube (d : ℕ) : Set (Fin d → ℝ) := Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi)

/-- The plane wave with an integer frequency. -/
def wave (x : Fin d → ℤ) (k : Fin d → ℝ) : ℂ :=
  Complex.exp (Complex.I * (∑ i, k i * (x i : ℝ) : ℝ))

theorem wave_zero (k : Fin d → ℝ) : wave 0 k = 1 := by simp [wave]

theorem wave_add (x y : Fin d → ℤ) (k : Fin d → ℝ) : wave (x + y) k = wave x k * wave y k := by
  rw [wave,wave,wave,← Complex.exp_add,← mul_add,← Complex.ofReal_add,← Finset.sum_add_distrib]
  simp only [Pi.add_apply,Int.cast_add,mul_add]

theorem conj_wave (x : Fin d → ℤ) (k : Fin d → ℝ) : conj (wave x k) = wave (-x) k := by
  rw [wave,wave,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
  simp only [Pi.neg_apply,Int.cast_neg,mul_neg,Finset.sum_neg_distrib,Complex.ofReal_neg,neg_mul]

theorem norm_wave (x : Fin d → ℤ) (k : Fin d → ℝ) : ‖wave x k‖ = 1 := by
  rw [wave,mul_comm,Complex.norm_exp_ofReal_mul_I]

theorem continuous_wave (x : Fin d → ℤ) : Continuous (wave x) := by
  unfold wave
  fun_prop

/-- Evaluation of a trigonometric polynomial at an angle. -/
def eval (k : Fin d → ℝ) : AddMonoidAlgebra ℂ (Fin d → ℤ) →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Fin d → ℤ)
    { toFun := fun x => wave x.toAdd k
      map_one' := wave_zero k
      map_mul' := fun x y => wave_add x.toAdd y.toAdd k }

theorem eval_single (k : Fin d → ℝ) (x : Fin d → ℤ) (c : ℂ) :
    eval k (AddMonoidAlgebra.single x c) = c * wave x k := by
  simp [eval]

theorem eval_apply (k : Fin d → ℝ) (g : AddMonoidAlgebra ℂ (Fin d → ℤ)) :
    eval k g = ∑ x ∈ g.coeff.support, g.coeff x * wave x k := by
  simp [eval,AddMonoidAlgebra.lift_apply,Finsupp.sum]

/-- A polynomial whose modulus has its only maximum on the cube at `p`. -/
def peak (p : Fin d → ℝ) : AddMonoidAlgebra ℂ (Fin d → ℤ) :=
  ∏ j, (AddMonoidAlgebra.single 0 (1/2) +
    AddMonoidAlgebra.single (Pi.single j 1) (Complex.exp (-(p j : ℂ) * Complex.I) / 2))

/-- The squared modulus of the peak polynomial. -/
def bell (p k : Fin d → ℝ) : ℝ := ∏ j, (1 + Real.cos (k j - p j)) / 2

theorem wave_single (j : Fin d) (n : ℤ) (k : Fin d → ℝ) :
    wave (Pi.single j n) k = Complex.exp ((n * k j : ℝ) * Complex.I) := by
  rw [wave,Finset.sum_eq_single j]
  · rw [Pi.single_eq_same,mul_comm Complex.I,mul_comm (k j)]
  · intro i _ hi
    simp [hi]
  · simp

theorem eval_peak (p k : Fin d → ℝ) :
    eval k (peak p) * conj (eval k (peak p)) = bell p k := by
  rw [peak,map_prod,map_prod,← Finset.prod_mul_distrib,bell,Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have he : eval k (AddMonoidAlgebra.single 0 (1/2) +
      AddMonoidAlgebra.single (Pi.single j 1) (Complex.exp (-(p j : ℂ) * Complex.I) / 2)) =
      (1 + Complex.exp ((k j - p j : ℝ) * Complex.I)) / 2 := by
    rw [map_add,eval_single,eval_single,wave_zero,wave_single,mul_one,
      div_mul_eq_mul_div (Complex.exp (-(p j : ℂ) * Complex.I)),← Complex.exp_add,add_div]
    refine congrArg (fun z => 1 / 2 + Complex.exp z / 2) ?_
    push_cast
    ring
  have hz : (1 + Complex.exp ((k j - p j : ℝ) * Complex.I)) / 2 =
      ((1 + Real.cos (k j - p j)) / 2 : ℝ) + (Real.sin (k j - p j) / 2 : ℝ) * Complex.I := by
    rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    push_cast
    ring
  rw [he,hz,Complex.mul_conj,Complex.normSq_add_mul_I]
  refine congrArg _ ?_
  linarith only [Real.sin_sq_add_cos_sq (k j - p j)]

theorem bell_self (p : Fin d → ℝ) : bell p p = 1 := by simp [bell]

theorem bell_nonneg (p k : Fin d → ℝ) : 0 ≤ bell p k :=
  Finset.prod_nonneg fun j _ => by linarith [Real.neg_one_le_cos (k j - p j)]

theorem continuous_bell (p : Fin d → ℝ) : Continuous (bell p) := by
  unfold bell
  fun_prop

theorem interior_cube :
    interior (cube d) = Set.pi Set.univ fun _ => Set.Ioo (-Real.pi) Real.pi := by
  rw [cube,← Set.pi_univ_Icc,interior_pi_set Set.finite_univ]
  simp only [interior_Icc]

theorem bell_lt {p k : Fin d → ℝ} (hp : p ∈ interior (cube d)) (hk : k ∈ cube d) (h : k ≠ p) :
    bell p k < bell p p := by
  rw [interior_cube] at hp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hf (j : Fin d) : 0 ≤ (1 + Real.cos (k j - p j)) / 2 ∧
      (1 + Real.cos (k j - p j)) / 2 ≤ 1 := by
    constructor <;> linarith [Real.neg_one_le_cos (k j - p j),Real.cos_le_one (k j - p j)]
  have hc : (1 + Real.cos (k i - p i)) / 2 < 1 := by
    have hb := hp i (Set.mem_univ i)
    refine lt_of_le_of_ne (hf i).2 fun he => hi ?_
    have hz : Real.cos (k i - p i) = 1 := by linarith only [he]
    have hl := hk.1 i
    have hr := hk.2 i
    dsimp only at hl hr
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hb.2]) (by linarith [hb.1])).mp hz
    linarith only [this]
  rw [bell_self,bell,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact (mul_le_of_le_one_right (hf i).1 (Finset.prod_le_one₀ (fun j _ => (hf j).1)
    fun j _ => (hf j).2)).trans_lt hc

/-- The normalized peak powers read the value at an interior point. -/
theorem tendsto_peak {G : (Fin d → ℝ) → ℂ} {p : Fin d → ℝ} (hp : p ∈ interior (cube d))
    (hG : IntegrableOn G (cube d)) (hc : ContinuousAt G p) :
    Tendsto (fun n : ℕ => (∫ k in cube d, bell p k ^ n)⁻¹ •
      ∫ k in cube d, bell p k ^ n • G k) atTop (𝓝 (G p)) :=
  tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_integrableOn
    isCompact_Icc (continuous_bell p).continuousOn (fun _ hk h => bell_lt hp hk h)
    (fun k _ => bell_nonneg p k) (by rw [bell_self]; exact one_pos)
    (subset_closure hp) hG hc.continuousWithinAt

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward
end
