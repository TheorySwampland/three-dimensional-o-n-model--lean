module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick.Cycle

/-! Take the number of sign steps to infinity at fixed label set.
The phase law is averaged before the limit, so no random denominator
or choice of a limiting law is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick

open Filter NormedSpace
open scoped Topology
open scoped ComplexConjugate
variable {I : Type} [DecidableEq I] [Fintype I]

variable {C : I → I → ℝ} {S : Finset I} {L : List (I → ℂ)}

omit [DecidableEq I] [Fintype I] in
theorem value_continuous (S : Finset I) : Continuous (value S) :=
  Complex.continuous_re.comp (continuous_apply _)

theorem slope_continuous (S : Finset I) (d : I → ℂ) : Continuous (slope S d) :=
  (value_continuous S).comp (second d).continuous

theorem mixed_continuous (S : Finset I) (d e : I → ℂ) : Continuous (mixed S d e) :=
  ((value_continuous S).comp ((first _).continuous.comp (second e).continuous)).add
    ((value_continuous S).comp ((second d).continuous.comp (second e).continuous))

omit [Fintype I] in
theorem charge_continuous (C : I → I → ℝ) (d e : I → ℂ) (S : Finset I) :
    Continuous (charge C d e S) :=
  (paths_continuous C _ _ S).comp (continuous_pi fun T => value_continuous T)

def covariance (S : Finset I) (d e : I → ℂ) (x : Pair I) :=
  value S x * mixed S d e x - 2 * slope S d x * slope S e x

theorem covariance_continuous (S : Finset I) (d e : I → ℂ) :
    Continuous (covariance S d e) :=
  ((value_continuous S).mul (mixed_continuous S d e)).sub
    ((continuous_const.mul (slope_continuous S d)).mul (slope_continuous S e))

def approx (L : List (I → ℂ)) (h : I → ℂ) (n : ℕ) :=
  run √n (cycle L n) (pair (product h) (product h))

def limit (L : List (I → ℂ)) (h : I → ℂ) :=
  exp (matrix L) (pair (product h) (product h))

theorem approx_limit (L : List (I → ℂ)) (h : I → ℂ) :
    Tendsto (approx L h) atTop (𝓝 (limit L h)) :=
  (continuous_id.clm_apply (continuous_const (y := pair (product h) (product h)))).continuousAt
    |>.tendsto |>.comp (tendsto_cycle L)

private theorem mul_gap {a b u v f s E : ℝ} (hf : 0 < f) (ha : a * f = u)
    (h : b - 2*a*v - s ≤ E) : f*b - 2*u*v ≤ f*(s+E) := by
  rw [← ha]
  linarith only [mul_le_mul_of_nonneg_left h hf.le]

set_option maxHeartbeats 800000 in
theorem finite_bound (h d e : I → ℂ)
    (hb : ∀ i j, (L.map fun v => ‖v i‖ * ‖v j‖).sum ≤ C i j)
    {n : ℕ} (hn : 0 < n) (hf : 0 < value S (approx L h n)) :
    covariance S d e (approx L h n) ≤ value S (approx L h n) *
      (charge C d e S (approx L h n) +
        fee C d e S / √n * growth √n (cycle L n) * square (product h)) := by
  have hr : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  let p := Branch.start h
  have hc (i j) : 0 ≤ C i j :=
    (List.sum_nonneg (l := L.map fun v => ‖v i‖ * ‖v j‖) (fun x hx => by
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
      positivity)).trans (hb i j)
  have he (i j) : ‖p.Q i j‖ + budget √n (cycle L n) i j ≤ C i j := by
    rw [budget_cycle _ hn]
    simpa [p,Branch.start] using hb i j
  let x := approx L h n
  let a := slope S d x / value S x
  have ha : a * value S x = slope S d x := div_mul_cancel₀ _ hf.ne'
  have hz : (pin S d a x).re = 0 := by rw [pin_re,ha,sub_self]
  have hu : gap C d e S a x ≤
      fee C d e S / √n * growth √n (cycle L n) * p.energy √n := adapt (p := p) (L := cycle L n) (d := d) (S := S) (a := a) hr hc e he hz
  rw [gap] at hu
  rw [show p.energy √n = square (product h) from Branch.initial_energy ..] at hu
  exact mul_gap hf ha hu

theorem bound (h d e : I → ℂ)
    (hb : ∀ i j, (L.map fun v => ‖v i‖ * ‖v j‖).sum ≤ C i j)
    (hf : 0 < value S (limit L h)) :
    covariance S d e (limit L h) ≤ value S (limit L h) * charge C d e S (limit L h) := by
  have ht := approx_limit L h
  have hv := (value_continuous S).continuousAt.tendsto.comp ht
  have he := (((tendsto_const_nhds (x := fee C d e S)).div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).mul
      (growth_cycle L)).mul_const (square (product h))
  rw [zero_mul,zero_mul] at he
  have hu := hv.mul (((charge_continuous C d e S).continuousAt.tendsto.comp ht).add he)
  rw [add_zero] at hu
  refine le_of_tendsto_of_tendsto ((covariance_continuous S d e).continuousAt.tendsto.comp ht)
    hu ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),hv.eventually (lt_mem_nhds hf)] with n hn h₁
  exact finite_bound h d e hb hn h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick
end
