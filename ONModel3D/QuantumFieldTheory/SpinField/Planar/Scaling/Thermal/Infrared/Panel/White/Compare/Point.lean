module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Absorb
import Mathlib.Tactic.Linarith

/-! Apply the centered affine comparison, pay the two trial coordinates
by the magnetic response and absorb the loss using a higher moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Point

open MeasureTheory
open scoped Real

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {ρ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {p : X → Y → ℝ}
    {D g : X → ℝ} {u : Y → ℝ} {v m : X → Fin 2 → ℝ} {w : Y → Fin 2 → ℝ} {a c Z θ r u₀ : ℝ}

omit [SecondCountableTopology X] in
private theorem center (hg : Measurable g) (hg' : ∀ x, |g x| ≤ 2)
    (hmean : (∫ x, g x ∂ρ.toMeasure) = 0) (hv : ∀ i, Continuous fun x => v x i)
    (w : Fin 2 → ℝ) (hc : ∀ i, |w i| ≤ c) :
    |∫ x, g x * (1 + ∑ i : Fin 2, w i * v x i) ∂ρ.toMeasure| ≤
      c * ∑ i : Fin 2, |∫ x, g x * v x i ∂ρ.toMeasure| := by
  have hi : Integrable g ρ.toMeasure := by
    simpa only [mul_one] using
      (masked (μ := ρ.toMeasure) hg hg' (continuous_const (y := (1:ℝ))))
  have hj (i) : Integrable (fun x => w i * (g x * v x i)) ρ.toMeasure :=
    (masked hg hg' (hv i)).const_mul _
  simp only [Fin.sum_univ_two, mul_add, mul_one, mul_left_comm (g _) (w _)]
  erw [integral_add hi ((hj 0).add (hj 1)), integral_add (hj 0) (hj 1), hmean, zero_add,
    integral_const_mul,integral_const_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (hc _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hc _) (abs_nonneg _))

theorem bound (hg : Measurable g) (hg' : ∀ x, |g x| ≤ 2)
    (hmean : (∫ x, g x ∂ρ.toMeasure) = 0) (hD : Continuous D) (hd : ∀ x, 0 ≤ D x)
    (hv : ∀ i, Continuous fun x => v x i) (hm : ∀ i, Continuous fun x => m x i)
    (ha : 0 < a) (hc : 0 ≤ c) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hZ : 0 ≤ Z)
    (hs : 128*c ≤ θ*a) (he : ∀ x i, |m x i - a*v x i| ≤ Z*√(D x))
    (hw : ∀ i, Continuous fun y => w y i) (hc' : ∀ y i, |w y i| ≤ c)
    (hc'' : c ≤ 1/4) (hv' : ∀ x i, |v x i| ≤ 1)
    (hp : Continuous p.uncurry) (hn : ∀ x y, 0 ≤ p x y)
    (hdist : ∀ x, (∫ y, (√(p x y) - √(1 + ∑ i : Fin 2, w y i * v x i))^2
      ∂ν.toMeasure) ≤ D x)
    (hu : Measurable u) (hu' : ∀ y, |u y| ≤ 2)
    (hr : r ∈ Set.Ioc (0:ℝ) (1/2)) (hu₀ : 0 < u₀) (hsmall : 256*(8*Z^2+2)*u₀ ≤ 1)
    (k : ℕ) (hk : 2 ≤ k) :
    (∫ x, ∫ y, (2*g x*u y - (u y)^2)*p x y ∂ν.toMeasure ∂ρ.toMeasure) ≤
      (1-r)*reward ρ g m θ + r*(∫ x, g x^2 ∂ρ.toMeasure) +
        1024*(8*Z^2+2)/(u₀*r)^(k-1) * (∫ x, D x^k ∂ρ.toMeasure) := by
  let q := fun x y => 1 + ∑ i : Fin 2, w y i * v x i
  have hq : Continuous q.uncurry := continuous_const.add (continuous_finsetSum _ fun i _ =>
    ((hw i).comp continuous_snd).mul ((hv i).comp continuous_fst))
  have hb (x y) : 1/2 ≤ q x y ∧ q x y ≤ 3/2 := by
    have h (i : Fin 2) : |w y i * v x i| ≤ 1/4 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hv' x i)).trans ((hc' y i).trans hc'')
    unfold q
    rw [Fin.sum_univ_two]
    constructor <;> linarith only [(abs_le.mp (h 0)).1, (abs_le.mp (h 0)).2,
      (abs_le.mp (h 1)).1, (abs_le.mp (h 1)).2]
  refine (square (ρ := ρ) (ν := ν) hp hq hn (fun x y => (hb x y).1)
    (fun x y => (hb x y).2) hD hdist hg hg' hu hu'
    (fun y => center hg hg' hmean hv (w y) (hc' y))).trans ?_
  exact absorb hg hg' hD hd (by positivity) (reward_nonneg ρ g m θ) hu₀ hr.1 hr.2
    (magnetic hg hg' hD hd hv hm ha hc hθ hθ' hZ hs he) hsmall k hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Point
end
