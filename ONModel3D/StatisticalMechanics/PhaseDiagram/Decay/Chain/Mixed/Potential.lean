module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Covariance

/-! The reflected square of a magnetic window depends on the direction only through its
bilinear product with its conjugate. Thus the scalar Newton potential tests the same
null windows in all colours. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R : ℕ} {f : Fin N → ℝ}

theorem echo_sum {α : Type} (ν : ProbabilityMeasure (SpinConfiguration N))
    (m : Normal) (k : ℤ) (s : Finset α) (c : α → ℝ) (F : α → SpinConfiguration N → ℂ)
    (hF : ∀ x, Continuous (F x)) :
    echo ν m k (fun σ => ∑ x ∈ s, (c x : ℂ) * F x σ) =
      ∑ x ∈ s, ∑ y ∈ s, c x * c y *
        (∫ σ, F x σ * conj (F y (σ ∘ m.mirror k)) ∂ν.toMeasure).re := by
  let Q (x y : α) (σ : SpinConfiguration N) := ((c x * c y : ℝ) : ℂ) *
    (F x σ * conj (F y (σ ∘ m.mirror k)))
  have hi (x y) : Integrable (Q x y) ν.toMeasure :=
    (continuous_const.mul ((hF x).mul (Complex.continuous_conj.comp
      ((hF y).comp (continuous_mirror m k))))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ : SpinConfiguration N) :
      (∑ x ∈ s, (c x : ℂ) * F x σ) * conj (∑ y ∈ s, (c y : ℂ) * F y (σ ∘ m.mirror k)) =
      ∑ x ∈ s, ∑ y ∈ s, Q x y σ := by
    rw [Finset.sum_mul]
    simp only [map_sum,map_mul,Complex.conj_ofReal,Finset.mul_sum,Q,Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h1 (x) := integrable_finsetSum s fun y _ => hi x y
  have h2 : echo ν m k (fun σ => ∑ x ∈ s, (c x : ℂ) * F x σ) =
      (∫ σ, ∑ x ∈ s, ∑ y ∈ s, Q x y σ ∂ν.toMeasure).re := by
    simp only [echo,he]
    exact integral_re (integrable_finsetSum s fun x _ => h1 x)
  rw [h2,integral_finsetSum _ fun x _ => h1 x,Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y,Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold Q
  rw [integral_const_mul,Complex.re_ofReal_mul]

theorem wave_echo (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (R : ℕ) (f : Fin N → ℝ) (w : Site →₀ ℝ) (m : Normal) (k : ℤ) :
    echo ν m k (wave i j ν R f w) =
      skew i f (-f) * ((w.sum fun y r => r * potential i j ν w (m.mirror k y)) / axial i j ν R) := by
  have h1 (x y : Site) :
      (∫ σ, (leg f x).value i j ν R σ * conj ((leg f y).value i j ν R (σ ∘ m.mirror k))
        ∂ν.toMeasure).re =
        skew i f (-f) * (charge i j 1 ν (m.mirror k y - x) / axial i j ν R) := by
    rw [← mean_pair h hij]
    simp only [mean,value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,leg,
      Label.value,Bool.false_eq_true,ite_false,look_neg,map_div₀,Complex.conj_ofReal]
    rfl
  have h2 := echo_sum ν m k w.support w (fun x => (leg f x).value i j ν R)
    fun _ => Label.continuous _
  refine h2.trans ?_
  rw [Finset.sum_comm]
  simp only [h1,Finsupp.sum,potential,Finset.sum_div,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem wave_echo_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1)
    (w : Site →₀ ℝ) (m : Normal) (k : ℤ) {B ζ : ℝ} (hζ : 0 < ζ)
    (hw : (w.sum fun _ r => |r|) ≤ B)
    (hp : ∀ y ∈ w.support, |potential i j ν w (m.mirror k y)| ≤
      ζ / (2 * (|B| + 1)) * axial i j ν R) :
    echo ν m k (wave i j ν R f w) ≤ ζ := by
  have ha := Growth.axial_pos h hij R
  have hs := skew_bounds hf (show ∑ a ∈ Finset.univ.erase i, (-f) a ^ 2 ≤ 1 by
    simpa only [Pi.neg_apply,neg_sq] using hf)
  rw [wave_echo h hij]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_of_nonneg hs.1,abs_div,abs_of_pos ha]
  refine (mul_le_mul_of_nonneg_right hs.2 (by positivity)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ ha]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two).trans ?_
  have h1 : ∑ x ∈ w.support, |w x * potential i j ν w (m.mirror k x)| ≤
      |B| * (ζ / (2 * (|B| + 1)) * axial i j ν R) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hw.trans (le_abs_self B)) (by positivity))
    rw [Finsupp.sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hp x hx) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left h1 zero_le_two).trans ?_
  field_simp
  linarith [mul_pos hζ ha]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
