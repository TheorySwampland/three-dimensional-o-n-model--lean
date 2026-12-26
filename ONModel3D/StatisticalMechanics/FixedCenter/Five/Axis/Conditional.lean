module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis.Layer

/-! Expectations on the two-layer circle graph and comparison of unconditioned
means by a separate comparison on each table of shares. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis

open MeasureTheory LeeYang PhaseDiagram
open scoped unitInterval

namespace Model

variable {V E : Type} [Fintype V] [Fintype E] (G : Model V E) (t : ℝ) (q : V → I)
  {F H : (V ⊕ V → Circle) → ℝ}

/-- The conditional angular average at a fixed table of squared radii. -/
def average (F : (V ⊕ V → Circle) → ℝ) : ℝ :=
  XY.angleAverage G.character (G.strength t q) 1 F

theorem integrable_angle (hF : Continuous F) :
    Integrable (fun z => F z * XY.angleWeight G.character (G.strength t q) 1 z)
      (XY.product (V ⊕ V)) :=
  (hF.mul (XY.continuous_angleWeight _ _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem average_const (r : ℝ) : G.average t q (fun _ => r) = r := by
  rw [average, XY.angleAverage, integral_const_mul]
  exact mul_div_cancel_right₀ r (XY.partition_pos _ _ _).ne'

theorem average_scale (r : ℝ) (F : (V ⊕ V → Circle) → ℝ) :
    G.average t q (fun z => r * F z) = r * G.average t q F := by
  simp only [average, XY.angleAverage, mul_assoc, integral_const_mul, mul_div_assoc]

theorem average_add (hF : Continuous F) (hH : Continuous H) :
    G.average t q (fun z => F z + H z) = G.average t q F + G.average t q H := by
  simp only [average, XY.angleAverage, add_mul, integral_add (G.integrable_angle t q hF)
    (G.integrable_angle t q hH), add_div]

theorem average_sub (hF : Continuous F) (hH : Continuous H) :
    G.average t q (fun z => F z - H z) = G.average t q F - G.average t q H := by
  simp only [average, XY.angleAverage, sub_mul, integral_sub (G.integrable_angle t q hF)
    (G.integrable_angle t q hH), sub_div]

theorem average_sum {f : V → (V ⊕ V → Circle) → ℝ} (hf : ∀ i, Continuous (f i)) :
    G.average t q (fun z => ∑ i, f i z) = ∑ i, G.average t q (f i) := by
  simp only [average, XY.angleAverage, Finset.sum_mul, integral_finsetSum _
    (fun i _ => G.integrable_angle t q (hf i)), Finset.sum_div]

theorem average_mono (hF : Continuous F) (hH : Continuous H) (h : ∀ z, F z ≤ H z) :
    G.average t q F ≤ G.average t q H :=
  div_le_div_of_nonneg_right (integral_mono (G.integrable_angle t q hF)
    (G.integrable_angle t q hH) fun z => mul_le_mul_of_nonneg_right (h z) (Real.exp_pos _).le)
    (XY.partition_pos _ _ _).le

theorem average_character (p : XY.Charge (V ⊕ V)) :
    G.average t q (fun z => XY.re (p z)) = XY.fourier G.character (G.strength t q) p := by
  rw [XY.fourier_eq]
  simp only [average, XY.realTest, ContinuousMap.coe_mk, mul_one]

theorem average_eq (f : (V → Spin 4) → ℝ) :
    (∫ z, f (fill q z) * Real.exp (G.action t (fill q z)) ∂XY.product (V ⊕ V)) =
      Real.exp (G.diagonal t q) * (G.average t q (fun z => f (fill q z)) *
        XY.partition G.character (G.strength t q) 1) := by
  simp only [average, XY.angleAverage, div_mul_cancel₀ _ (XY.partition_pos _ _ _).ne',
    G.weight_fill, mul_left_comm (f _), integral_const_mul]

theorem mean_mono_of_average {f g : (V → Spin 4) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ q, G.average t q (fun z => f (fill q z)) ≤ G.average t q (fun z => g (fill q z))) :
    mean (G.action t) f ≤ mean (G.action t) g := by
  have hi (φ : (V → Spin 4) → ℝ) (hφ : Continuous φ) :
      Integrable (fun q : V → I =>
        ∫ z, φ (fill q z) * Real.exp (G.action t (fill q z)) ∂XY.product (V ⊕ V)) volume := by
    have hc : Continuous (fun p : (V → I) × (V ⊕ V → Circle) =>
        φ (fill p.1 p.2) * Real.exp (G.action t (fill p.1 p.2))) :=
      (hφ.mul (G.continuous_action t).rexp).comp continuous_fill
    exact (hc.integrable_of_hasCompactSupport
      (μ := volume.prod (XY.product (V ⊕ V))) (.of_compactSpace _)).integral_prod_left
  rw [mean, mean, integral_fill (F := fun η => f η * Real.exp (G.action t η)) (hf.mul (G.continuous_action t).rexp),
    integral_fill (F := fun η => g η * Real.exp (G.action t η)) (hg.mul (G.continuous_action t).rexp)]
  refine div_le_div_of_nonneg_right (integral_mono (hi _ hf) (hi _ hg) fun q => ?_)
    (LeeYang.partition_pos (G.continuous_action t)).le
  dsimp only
  rw [G.average_eq, G.average_eq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h q) (XY.partition_pos _ _ _).le)
    (Real.exp_pos _).le

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis
end
