module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Side
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Radius
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Wave
public import Mathlib.Algebra.Polynomial.AlgebraMap
import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Zero

/-! Polynomials of the lattice Laplacian applied to a point, plateau/border.md.
A polynomial of degree `n` gives a window on the box of radius `n`, its values are the
Fourier coefficients of the polynomial of the symbol, and its square sum is the square
integral of that polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Smooth

open MeasureTheory Polynomial
open Duration (Window)
open Infrared (scalarLaplace step)
open Radial (lap rad)
open Walk (Cube grid wave symbol)

/-- The symbol of the positive lattice Laplacian. -/
def rate (p : Cube) : ℝ := 6 * (1 - symbol p)

theorem continuous_rate : Continuous rate :=
  continuous_const.mul (continuous_const.sub Walk.continuous_symbol)

theorem lap_wave (x : Site) (p : Cube) : lap (fun y => wave y p) x = rate p * wave x p := by
  have h := Walk.wave_step x p
  have hs : lap (fun y => wave y p) x =
      6 * wave x p - ∑ i, (wave (x - step i) p + wave (x + step i) p) := by
    simp only [lap, Fin.sum_univ_three]
    ring
  rw [hs, rate]
  linear_combination (-12) * h

/-- The lattice Laplacian as a linear map. -/
def operator : Window →ₗ[ℝ] Window where
  toFun := scalarLaplace
  map_add' := Energy.scalarLaplace_add
  map_smul' c f := by
    ext x
    simp only [Infrared.scalarLaplace_apply, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply,
      Fin.sum_univ_three]
    ring

/-- A polynomial of the Laplacian applied to the origin. -/
def kernel (q : ℝ[X]) : Window := aeval operator q (Finsupp.single 0 1)

theorem kernel_add (q g : ℝ[X]) : kernel (q + g) = kernel q + kernel g := by
  simp [kernel]

theorem kernel_sub (q g : ℝ[X]) : kernel (q - g) = kernel q - kernel g := by
  simp [kernel]

theorem kernel_one : kernel 1 = Finsupp.single 0 1 := by simp [kernel]

theorem kernel_const (a : ℝ) : kernel (C a) = Finsupp.single 0 a := by
  simp [kernel, Module.algebraMap_end_apply]

theorem kernel_X_mul (q : ℝ[X]) : kernel (X * q) = scalarLaplace (kernel q) := by
  simp only [kernel, map_mul, aeval_X, mul_apply_eq_comp]
  rfl

theorem integrable_mode (q : ℝ[X]) (x : Site) :
    Integrable (fun p => q.eval (rate p) * wave x p) grid :=
  ((q.continuous.comp continuous_rate).mul (Walk.continuous_wave x)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem induct {P : ℝ[X] → Prop} (hC : ∀ a, P (C a)) (ha : ∀ q g, P q → P g → P (q + g))
    (hX : ∀ q, P q → P (X * q)) (q : ℝ[X]) : P q := by
  induction q using Polynomial.induction_on with
  | C a => exact hC a
  | add q g hq hg => exact ha q g hq hg
  | monomial n a h =>
    have := hX _ h
    rwa [show X * (C a * X ^ n) = C a * X ^ (n + 1) by ring] at this

/-- The values are Fourier coefficients. -/
theorem kernel_apply (q : ℝ[X]) (x : Site) :
    kernel q x = ∫ p, q.eval (rate p) * wave x p ∂grid := by
  induction q using induct generalizing x with
  | hC a =>
    simp only [kernel_const, eval_C, integral_const_mul, Walk.integral_wave, Finsupp.single_apply,
      eq_comm (a := (0 : Site))]
    split_ifs <;> simp
  | ha q g hq hg =>
    simp only [kernel_add, Finsupp.add_apply, hq, hg, eval_add, add_mul]
    rw [integral_add (integrable_mode q x) (integrable_mode g x)]
  | hX q hq =>
    have h (p : Cube) : (X * q).eval (rate p) * wave x p =
        ∑ k : Fin 3, ((q.eval (rate p) * wave x p - q.eval (rate p) * wave (x + step k) p) +
          (q.eval (rate p) * wave x p - q.eval (rate p) * wave (x - step k) p)) := by
      have := lap_wave x p
      simp only [lap, Fin.sum_univ_three] at this
      simp only [eval_mul, eval_X, Fin.sum_univ_three]
      linear_combination (-q.eval (rate p)) * this
    have hi := integrable_mode q
    simp only [kernel_X_mul, Infrared.scalarLaplace_apply, h, hq]
    have hj (y : Site) := (hi x).sub (hi y)
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
      (integral_finsetSum _ fun k _ => (hj (x + step k)).add (hj (x - step k))).symm
    refine Eq.trans ?_ (integral_add (hj (x + step k)) (hj (x - step k))).symm
    exact congrArg₂ (· + ·) (integral_sub (hi _) (hi _)).symm (integral_sub (hi _) (hi _)).symm

/-- The Fourier transform is the polynomial of the symbol. -/
theorem kernel_wave (q : ℝ[X]) (p : Cube) :
    ((kernel q).sum fun x a => a * wave x p) = q.eval (rate p) := by
  induction q using induct with
  | hC a => rw [kernel_const, Finsupp.sum_single_index (zero_mul _), Walk.wave_zero, mul_one, eval_C]
  | ha q g hq hg =>
    rw [kernel_add, Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      hq, hg, eval_add]
  | hX q hq =>
    rw [kernel_X_mul, Energy.sum_scalarLaplace _ fun x => wave x p, eval_mul, eval_X, ← hq,
      Finsupp.mul_sum]
    refine Finsupp.sum_congr fun x _ => ?_
    rw [lap_wave]
    ring

/-- The square sum of the window. -/
theorem kernel_square (q : ℝ[X]) :
    ∑ x ∈ (kernel q).support, kernel q x ^ 2 = ∫ p, q.eval (rate p) ^ 2 ∂grid := by
  have h (p : Cube) : q.eval (rate p) ^ 2 =
      ∑ x ∈ (kernel q).support, kernel q x * (q.eval (rate p) * wave x p) := by
    rw [sq]
    nth_rw 2 [← kernel_wave q p]
    rw [Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [h]
  rw [integral_finsetSum _ fun x _ => (integrable_mode q x).const_mul _]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_const_mul, ← kernel_apply, sq]

theorem laplace_support {f : Window} {n : ℕ} (h : f.support ⊆ box n) :
    (scalarLaplace f).support ⊆ box (n + 1) := by
  intro x hx
  by_contra h0
  rw [Radial.mem_box_iff] at h0
  have hz {y : Site} (hy : n < rad y) : f y = 0 :=
    Finsupp.notMem_support_iff.mp fun h1 => by
      have := Radial.mem_box_iff.mp (h h1)
      omega
  refine Finsupp.mem_support_iff.mp hx ?_
  rw [Infrared.scalarLaplace_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h1 := Radial.rad_le_add_step x k
  have h2 := Radial.rad_le_sub_step x k
  rw [hz (y := x) (by omega), hz (y := x + step k) (by omega), hz (y := x - step k) (by omega)]
  simp

/-- The support is bounded by the degree. -/
theorem kernel_support {q : ℝ[X]} {n : ℕ} (h : q.natDegree ≤ n) :
    (kernel q).support ⊆ box n := by
  have hp (k : ℕ) : ((operator ^ k) (Finsupp.single 0 1)).support ⊆ box k := by
    induction k with
    | zero =>
      intro x hx
      have := Finsupp.support_single_subset hx
      rw [Finset.mem_singleton] at this
      rw [this, Radial.mem_box_iff]
      simp [rad]
    | succ k hk =>
      rw [pow_succ', mul_apply_eq_comp]
      exact laplace_support hk
  intro x hx
  by_contra h0
  refine Finsupp.mem_support_iff.mp hx ?_
  rw [kernel, aeval_eq_sum_range, LinearMap.sum_apply, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [LinearMap.smul_apply, Finsupp.smul_apply]
  refine (congrArg _ (Finsupp.notMem_support_iff.mp fun h1 => ?_)).trans (smul_zero _)
  refine h0 (Radial.mem_box_iff.mpr ((Radial.mem_box_iff.mp (hp k h1)).trans ?_))
  have := Finset.mem_range.mp hk
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Smooth
end
