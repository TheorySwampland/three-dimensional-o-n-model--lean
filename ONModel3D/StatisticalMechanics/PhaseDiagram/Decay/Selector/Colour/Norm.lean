module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour.Wick

/-! The reflected norm of the magnetic square. Internal pairings vanish
after projection onto opposite charges. The two cross pairings retain a factor
of three each. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open scoped ComplexConjugate
open scoped Classical ENNReal Topology


variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {D n : ℕ} {u : ℝ}

theorem bilinear {V W : Type} [Fintype V] [Fintype W] (ν : ProbabilityMeasure (SpinConfiguration N))
    (a : V → ℂ) (b : W → ℂ) {X : V → SpinConfiguration N → ℂ} {Y : W → SpinConfiguration N → ℂ}
    (hX : ∀ v, Continuous (X v)) (hY : ∀ w, Continuous (Y w)) :
    (∫ s, (∑ v, a v * X v s) * (∑ w, b w * Y w s) ∂ν.toMeasure) =
      ∑ v, ∑ w, a v * b w * ∫ s, X v s * Y w s ∂ν.toMeasure := by
  have hi (v : V) (w : W) : Integrable (fun s => a v * X v s * (b w * Y w s)) ν.toMeasure :=
    ((continuous_const.mul (hX v)).mul (continuous_const.mul (hY w))
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum _ fun v _ => integrable_finsetSum _ fun w _ => hi v w]
  refine sum_congr rfl fun v _ => ?_
  rw [integral_finsetSum _ fun w _ => hi v w]
  refine sum_congr rfl fun w _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ => mul_mul_mul_comm _ _ _ _)

theorem sum_wick (r : ℂ) (u : ℝ) :
    (∑ a, ∑ b, chi 1 a * chi (-1) b * (r + if a = b then 2 * (u : ℂ) ^ 2 else 0)) =
      6 * (u : ℂ) ^ 2 := by
  have h1 : ∑ b, chi (-1) b = 0 := by rw [chi_sum, ite_eq_right (by decide)]
  have h2 : ∑ a, chi 1 a * chi (-1) a = 3 := by
    simp only [← chi_add, add_neg_cancel, chi_zero, sum_const, card_univ, ZMod.card]
    norm_num
  simp only [mul_add, sum_add_distrib, mul_ite_zero, sum_ite_eq, mem_univ, ite_true, ← sum_mul,
    ← mul_sum, h1, mul_zero, zero_mul, zero_add, h2]
  ring

variable (E : Frame N)

/-- A pair of ordinary labels projected onto a cyclic charge. -/
def component (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (D R : ℕ)
    (p : ZMod 3) (f f' : Space → ℝ) (s : SpinConfiguration N) : ℂ :=
  ∑ a, chi p a * duo E i j ν D R a f f' s

theorem continuous_component (D R : ℕ) (p : ZMod 3) (f f' : Space → ℝ) :
    Continuous (component E i j ν D R p f f') :=
  continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_duo E _ _ a _ _)

theorem tendsto_component (hC : Chain.Colour i j ν) {f f' k k' : Space → ℝ}
    (hp : Paired D f f' k k' u) :
    Tendsto (fun R => ∫ s, component E i j ν D R 1 f f' s *
      component E i j ν D R (-1) k k' s ∂ν.toMeasure) atTop (𝓝 (6 * (u : ℂ) ^ 2)) := by
  rw [← sum_wick ((Hit.pair f' f : ℂ) * Hit.pair k' k)]
  refine (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
    (wick E hC hp a b).const_mul (chi 1 a * chi (-1) b)).congr fun R => ?_
  exact (bilinear ν (chi 1) (chi (-1)) (fun a => continuous_duo E D R a f f')
    (fun b => continuous_duo E D R b k k')).symm

theorem magnetic_sum (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (D R : ℕ)
    (p : ZMod 3) (t : ℝ) (f f' : Fin n → Space → ℝ) (s : SpinConfiguration N) :
    magnetic E i j ν D R p t f f' s = ∑ k, (t : ℂ) * component E i j ν D R p (f k) (f' k) s := by
  simp only [magnetic, component, mul_sum]

theorem tendsto_norm (hC : Chain.Colour i j ν) {f f' k k' : Fin n → Space → ℝ}
    {v : Fin n → Fin n → ℝ} (hp : ∀ a b, Paired D (f a) (f' a) (k b) (k' b) (v a b))
    (t : ℝ) :
    Tendsto (fun R => ∫ s, magnetic E i j ν D R 1 t f f' s *
      magnetic E i j ν D R (-1) t k k' s ∂ν.toMeasure)
      atTop (𝓝 ((6 * t ^ 2 * ∑ a, ∑ b, v a b ^ 2 : ℝ) : ℂ)) := by
  have h1 := tendsto_finsetSum univ fun a _ => tendsto_finsetSum univ fun b _ =>
    (tendsto_component E hC (hp a b)).const_mul ((t : ℂ) * t)
  have h2 : (∑ a, ∑ b, (t : ℂ) * t * (6 * (v a b : ℂ) ^ 2)) =
      ((6 * t ^ 2 * ∑ a, ∑ b, v a b ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h2] at h1
  refine h1.congr fun R => ?_
  simp only [magnetic_sum]
  exact (bilinear ν (fun _ => t) (fun _ => t)
    (fun a => continuous_component E D R 1 (f a) (f' a))
    (fun b => continuous_component E D R (-1) (k b) (k' b))).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour
end
