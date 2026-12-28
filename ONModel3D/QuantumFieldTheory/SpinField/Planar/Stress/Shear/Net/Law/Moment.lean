module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Window
import Mathlib.Analysis.Convex.Mul

/-! Uniform ordinary moments of nonnegative windows and their differences.
Velocity windows can have either sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open scoped ComplexConjugate

variable {μ : FieldLaw 2} {B : ℝ} {g p q : RealTest}

theorem magnetic_even (hm : RegularLaw μ) (hg : Window g) (hB : 0 ≤ B)
    (hv : (moment μ [g] [g]).re ≤ B) (n : ℕ) :
    Integrable (fun ω => ‖magnetic ω g‖ ^ (2*n)) μ.toMeasure ∧
      (∫ ω, ‖magnetic ω g‖ ^ (2*n) ∂μ.toMeasure) ≤ n.factorial * B^n := by
  let a : FirstZero.Label := ⟨g, hg⟩
  let w := List.replicate n a
  have hb := hm.stable.bound w w hB (fun b hb c hc => by
    rw [List.eq_of_mem_replicate hb,List.eq_of_mem_replicate hc]
    exact hv)
  rw [hm.stable.norm_eq, show w.length = n from List.length_replicate] at hb
  have hw := integrable_word hm.products (List.replicate n g) (List.replicate n g)
  have he : (fun ω => ‖magnetic ω g‖ ^ (2*n)) = fun ω =>
      (((List.replicate n g).map (magnetic ω)).prod *
        conj ((List.replicate n g).map (magnetic ω)).prod).re := by
    funext ω
    simp only [List.map_replicate, List.prod_replicate, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, norm_pow, Complex.ofReal_re, ← pow_mul, Nat.mul_comm n 2]
  rw [he]
  refine ⟨hw.re, (integral_re hw).le.trans ?_⟩
  simpa only [table, w, a, List.map_replicate, moment] using! hb

private theorem component_abs (ω : Field 2) (i : Fin 2) (g : RealTest) :
    |ω (componentTest (N := 2) i g)| ≤ ‖magnetic ω g‖ := by
  fin_cases i
  · change |ω (componentTest 0 g)| ≤ ‖magnetic ω g‖
    simpa [magnetic] using Complex.abs_re_le_norm (magnetic ω g)
  · change |ω (componentTest 1 g)| ≤ ‖magnetic ω g‖
    simpa [magnetic] using Complex.abs_im_le_norm (magnetic ω g)

theorem component_even (hm : RegularLaw μ) (hg : Window g) (hB : 0 ≤ B)
    (hv : (moment μ [g] [g]).re ≤ B) (i : Fin 2) (n : ℕ) :
    (∫ ω, (ω (componentTest i g)) ^ (2*n) ∂μ.toMeasure) ≤ n.factorial * B^n := by
  obtain ⟨hi, hb⟩ := magnetic_even hm hg hB hv n
  refine le_trans (integral_mono (integrable_power hm.products _ _) hi (fun ω => ?_)) hb
  rw [← (even_two_mul n).pow_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (component_abs ω i g) _

private theorem even_sub (a b : ℝ) (n : ℕ) :
    (a-b)^(2*n) ≤ (4:ℝ)^n/2 * (a^(2*n) + b^(2*n)) := by
  have h := (even_two_mul n).convexOn_pow.2 (Set.mem_univ (2*a)) (Set.mem_univ (-(2*b)))
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, (even_two_mul n).neg_pow,
    show (1:ℝ)/2*(2*a)+1/2*(-(2*b)) = a-b by ring, mul_pow] at h
  rw [show (2:ℝ)^(2*n)=4^n by rw [pow_mul]; norm_num] at h
  exact h.trans_eq (by ring)

theorem component_sub_even (hm : RegularLaw μ) (hq : Window q) (hp : Window p) (hB : 0 ≤ B)
    (hu : (moment μ [q] [q]).re ≤ B) (hv : (moment μ [p] [p]).re ≤ B) (i : Fin 2) (n : ℕ) :
    (∫ ω, (ω (componentTest i (q-p))) ^ (2*n) ∂μ.toMeasure) ≤ n.factorial * (4*B)^n := by
  have hi := integrable_power hm.products (componentTest i q) (2*n)
  have hj := integrable_power hm.products (componentTest i p) (2*n)
  refine le_trans (integral_mono (integrable_power hm.products _ _)
    ((hi.add hj).const_mul ((4:ℝ)^n/2)) (fun ω => ?_)) ?_
  · rw [show componentTest (N := 2) i (q-p) = componentTest (N := 2) i q - componentTest (N := 2) i p by
      simp only [componentTest, map_sub], map_sub]
    exact even_sub _ _ _
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add hi hj]
    refine (mul_le_mul_of_nonneg_left (add_le_add (component_even hm hq hB hu i n)
      (component_even hm hp hB hv i n)) (by positivity : 0 ≤ (4:ℝ)^n/2)).trans_eq ?_
    rw [mul_pow]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
