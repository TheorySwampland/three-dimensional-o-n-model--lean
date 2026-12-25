module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Table
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Window

/-! The reflected square of two equal legs at the origin and one opposite window as a
double sum of tables with two double labels, large-charge/tensorhardy.md (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Finset MeasureTheory
open Duration (Window window unit window_unit)
open Growth (table labels)
open Ratio (fork wave echo)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem mirror_apply (k : Fin 3) (s : ℤ) (x : Site) (l : Fin 3) :
    (Normal.axis k).mirror s x l = if l = k then s - x k else x l := by
  rw [Normal.axis_mirror]
  by_cases h : l = k
  · subst l
    simp [axisReflection]
  · simp [axisReflection, h]

theorem mirror_zero (k : Fin 3) (s : ℤ) : (Normal.axis k).mirror s 0 = Pi.single k s := by
  funext l
  rw [mirror_apply, Pi.single_apply]
  simp

/-- The mirror keeps the distance to the image of the origin. -/
theorem radius_image (k : Fin 3) (s : ℤ) (x : Site) :
    radius ((Normal.axis k).mirror s x - (Normal.axis k).mirror s 0) = radius x := by
  refine le_antisymm (Growth.radius_le_iff.mpr fun l => ?_) (Growth.radius_le_iff.mpr fun l => ?_)
  · have := Growth.coord_le x l
    rw [Pi.sub_apply, mirror_apply, mirror_apply]
    split_ifs with h
    · subst h; simpa using this
    · simpa using this
  · have := Growth.coord_le ((Normal.axis k).mirror s x - (Normal.axis k).mirror s 0) l
    rw [Pi.sub_apply, mirror_apply, mirror_apply] at this
    split_ifs at this with h
    · subst h; simpa using this
    · simpa using this

/-- Two sites on one side of a distant plane are far from each other after reflection. -/
theorem image_far (k : Fin 3) {s : ℤ} {r M : ℕ} (hs : 2 * r + M ≤ s.natAbs) {x y : Site}
    (hx : radius x ≤ r) (hy : radius y ≤ r) : M ≤ radius (y - (Normal.axis k).mirror s x) := by
  have h1 := Growth.coord_le (y - (Normal.axis k).mirror s x) k
  have h2 := (Growth.coord_le x k).trans hx
  have h3 := (Growth.coord_le y k).trans hy
  rw [Pi.sub_apply, mirror_apply, ite_eq_left rfl] at h1
  omega

/-- Two legs at the origin and the opposite leg of a window. -/
def prong (i j : Fin N) (f : Window) (σ : SpinConfiguration N) : ℂ :=
  window i j (unit 0) σ ^ 2 * conj (window i j f σ)

theorem echo_prong (f : Window) (k : Fin 3) (s : ℤ) :
    echo ν (prong i j f) (.axis k) s = ∑ p ∈ f.support ×ˢ f.support,
      f p.1 * f p.2 * table i j ν {0, 0, (Normal.axis k).mirror s p.2}
        {p.1, (Normal.axis k).mirror s 0, (Normal.axis k).mirror s 0} := by
  refine Tensor.integral_expand _ (fun p : Site × Site => f p.1 * f p.2) _ _ fun σ => ?_
  have h0 (σ : SpinConfiguration N) : prong i j f σ =
      coord i j (σ 0) ^ 2 * ∑ y ∈ f.support, (f y : ℂ) * conj (coord i j (σ y)) := by
    rw [prong, window_unit, window, Finsupp.sum, map_sum]
    simp only [map_mul, Complex.conj_ofReal]
  rw [h0, h0, map_mul, map_pow, map_sum]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, Function.comp_apply]
  rw [show ∀ A B C D : ℂ, A * B * (C * D) = A * C * (B * D) from fun A B C D => by ring,
    sum_mul_sum, mul_sum, sum_product]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y' _ => ?_
  simp only [labels, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]
  push_cast
  ring

/-- The reflected square is at most the largest table times the square of the weight. -/
theorem echo_prong_le {f : Window} {k : Fin 3} {s : ℤ} {T K : ℝ} (hT : 0 ≤ T)
    (hK : ∑ y ∈ f.support, |f y| ≤ K)
    (h0 : ∀ y y', 0 ≤ table i j ν {0, 0, (Normal.axis k).mirror s y'}
        {y, (Normal.axis k).mirror s 0, (Normal.axis k).mirror s 0})
    (h : ∀ y ∈ f.support, ∀ y' ∈ f.support,
      table i j ν {0, 0, (Normal.axis k).mirror s y'}
        {y, (Normal.axis k).mirror s 0, (Normal.axis k).mirror s 0} ≤ T) :
    echo ν (prong i j f) (.axis k) s ≤ K ^ 2 * T := by
  rw [echo_prong, sum_product]
  have hs : 0 ≤ ∑ y ∈ f.support, |f y| := sum_nonneg fun _ _ => abs_nonneg _
  calc _ ≤ ∑ y ∈ f.support, ∑ y' ∈ f.support, |f y| * |f y'| * T := by
        refine sum_le_sum fun y hy => sum_le_sum fun y' hy' => ?_
        rw [← abs_mul]
        exact (mul_le_mul_of_nonneg_right (le_abs_self _) (h0 y y')).trans
          (mul_le_mul_of_nonneg_left (h y hy y' hy') (abs_nonneg _))
    _ = (∑ y ∈ f.support, |f y|) ^ 2 * T := by
        rw [sq, sum_mul_sum, sum_mul]
        exact sum_congr rfl fun y _ => (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hK 2) hT

theorem echo_fork (a : ℕ) (k : Fin 3) (s : ℤ) :
    echo ν (fork i j a) (.axis k) s = ∑ p ∈ (wave a).support ×ˢ (wave a).support,
      wave a p.1 * wave a p.2 * table i j ν {0, 0, (Normal.axis k).mirror s p.2}
        {p.1, (Normal.axis k).mirror s 0, (Normal.axis k).mirror s 0} := echo_prong (wave a) k s

/-- The reflected square is at most the largest table times the square of the weight,
for the Laplace window. -/
theorem echo_fork_le {a : ℕ} {k : Fin 3} {s : ℤ} {T K : ℝ} (hT : 0 ≤ T)
    (hK : ∑ y ∈ (wave a).support, |wave a y| ≤ K)
    (h0 : ∀ y y', 0 ≤ table i j ν {0, 0, (Normal.axis k).mirror s y'}
        {y, (Normal.axis k).mirror s 0, (Normal.axis k).mirror s 0})
    (h : ∀ y ∈ (wave a).support, ∀ y' ∈ (wave a).support,
      table i j ν {0, 0, (Normal.axis k).mirror s y'}
        {y, (Normal.axis k).mirror s 0, (Normal.axis k).mirror s 0} ≤ T) :
    echo ν (fork i j a) (.axis k) s ≤ K ^ 2 * T :=
  echo_prong_le hT hK h0 h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
