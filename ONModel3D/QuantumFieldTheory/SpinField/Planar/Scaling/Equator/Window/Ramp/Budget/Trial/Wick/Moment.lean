module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wick.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Spin
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Bound
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Orthogonal

/-!
# Moments of the aligned coordinate on a finite graph

The coordinate along the field is a character of the angles. The mean of a
product of nonnegative combinations of these coordinates is therefore
nonnegative, and it grows with all couplings, all fields and all coefficients.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wick

open Finset MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.PhaseDiagram.XY
open LayerBridge.Capacity (exchange)
open Stiffness.Slab (act)
open FixedCenter.Large.Plane (re_points)

variable {V E ι : Type} [Fintype V] [Fintype E] (x y : E → V) {L L' : E → ℝ} {a a' : V → ℝ}

/-- The charges of the edges and of the field. -/
def charges (x y : E → V) : E ⊕ V → Charge V :=
  Sum.elim (fun e => evaluation (x e) / evaluation (y e)) evaluation

theorem weight_spin (L : E → ℝ) (a : V → ℝ) (σ : V → Spin 2) :
    angleWeight (charges x y) (Sum.elim L a) 1 (points V σ) =
      Real.exp (act (N := 2) 0 x y L a σ) := by
  refine congrArg Real.exp ?_
  rw [Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (sum_congr rfl fun e _ => ?_) (sum_congr rfl fun k _ => ?_)
  · rw [inner_eq]
    change L e * re (point (σ (x e)) / point (σ (y e)) * 1) = _
    rw [mul_one]
  · change a k * re (points V σ k * 1) = _
    rw [mul_one, re_points]

/-- A mean of spins as a mean of angles. -/
theorem spin_average (L : E → ℝ) (a : V → ℝ) (F : (V → Circle) → ℝ) :
    LeeYang.mean (act (N := 2) 0 x y L a) (fun σ => F (points V σ)) =
      angleAverage (charges x y) (Sum.elim L a) 1 F := by
  have he (G : (V → Circle) → ℝ) :=
    (points_preserving V).integral_comp (points V).measurableEmbedding G
  let W := angleWeight (charges x y) (Sum.elim L a) 1
  rw [angleAverage, partition, ← he W, ← he (fun z => F z * W z), LeeYang.mean, LeeYang.partition]
  dsimp only [W]
  simp only [weight_spin]

/-- A product of combinations of the coordinates along the field. -/
def cosine (p : ι → V → ℝ) (s : Finset ι) (σ : V → Spin 2) : ℝ :=
  ∏ i ∈ s, ∑ k, p i k * (σ k).val 0

theorem cosine_ray (p : ι → V → ℝ) (s : Finset ι) (σ : V → Spin 2) :
    cosine p s σ = ∏ i ∈ s, ray evaluation (p i) 1 (points V σ) := by
  refine prod_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  change _ = p i k * re (points V σ k * 1)
  rw [mul_one, re_points]

theorem cosine_average (L : E → ℝ) (a : V → ℝ) (p : ι → V → ℝ) (s : Finset ι) :
    LeeYang.mean (act (N := 2) 0 x y L a) (cosine p s) =
      angleAverage (charges x y) (Sum.elim L a) 1 (fun z => ∏ i ∈ s, ray evaluation (p i) 1 z) := by
  rw [show cosine p s = fun σ => ∏ i ∈ s, ray evaluation (p i) 1 (points V σ) from
    funext (cosine_ray p s)]
  exact spin_average x y L a fun z => ∏ i ∈ s, ray evaluation (p i) 1 z

variable [DecidableEq ι] {p p' : ι → V → ℝ}

theorem cosine_mono (hL : 0 ≤ L) (hL' : L ≤ L') (ha : 0 ≤ a) (ha' : a ≤ a')
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ p' i) (s : Finset ι) :
    LeeYang.mean (act (N := 2) 0 x y L a) (cosine p s) ≤
      LeeYang.mean (act (N := 2) 0 x y L' a') (cosine p' s) := by
  rw [cosine_average, cosine_average]
  refine (le_abs_self _).trans (product_le (charges x y) (Sum.rec hL ha) (Sum.rec hL' ha') 1
    evaluation (fun i k => ?_) (fun _ => 1) s)
  rw [abs_of_nonneg (hp i k)]
  exact hp' i k

theorem cosine_nonneg (hL : 0 ≤ L) (ha : 0 ≤ a) (hp : ∀ i, 0 ≤ p i) (s : Finset ι) :
    0 ≤ LeeYang.mean (act (N := 2) 0 x y L a) (cosine p s) := by
  rw [cosine_average]
  exact (abs_nonneg _).trans (product_le (charges x y) (Sum.rec hL ha) (fun _ => le_rfl) 1
    evaluation (fun i k => (abs_of_nonneg (hp i k)).le) (fun _ => 1) s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wick
end
