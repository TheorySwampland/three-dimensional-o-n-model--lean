module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Difference

/-! The scalar coefficient of a mode is integrated last, over the compact
stress window. The magnetic section bound is uniform in its center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

variable {n : ℕ} {f : Fin (n+1) → SpinTest 2} {x : Point 2} {i : Fin (n+1)}
  {l : Fin (n+1) → Fin 2} {y : Config 2 (n+1)} {u v C P Q : ℝ} {j : ℕ} {a : Mode}
variable {A : Point 2 → Tensor}

def channelCost (Δ P Q C : ℝ) (f : Fin (n+1) → SpinTest 2) (A : Point 2 → Tensor)
    (i : Fin (n+1)) (a : Mode) : ℝ :=
  (∫ x, |component a (A x)|) * (fixedCost Δ P C f i + movingCost Δ Q C f i)

theorem channelCost_nonneg (hP : 0 < P) (hQ : 0 < Q) (hC : 0 < C)
    (Δ : ℝ) (f : Fin (n+1) → SpinTest 2) (A : Point 2 → Tensor)
    (i : Fin (n+1)) (a : Mode) : 0 ≤ channelCost Δ P Q C f A i a :=
  mul_nonneg (integral_nonneg fun _ => abs_nonneg _)
    (add_nonneg (fixedCost_nonneg hP hC Δ f i) (movingCost_nonneg hQ hC Δ f i))

theorem channel_sample (G : ScalarStressKernel 2 (Fin 2)) (Δ B q : ℝ) (j : ℕ)
    (f : Fin (n+1) → SpinTest 2) (A : Point 2 → Tensor) (i : Fin (n+1))
    (l : Fin (n+1) → Fin 2) (a : Mode) (x : Point 2) (y : Config 2 (n+1)) :
    channel G Δ B (4*shellSize j*q) j f A i l a (x,y) =
      component a (A x) * sample G Δ B q a j f x i l y := by
  rw [channel, sample, reading, factor_eq, splitStress_smul]
  ring

theorem channel_integral (hr : Control G Δ B n a P Q q)
    (hΔ : 0 < Δ) (hΔ' : Δ < 3/4) (hf : ∀ b, HasCompactSupport ⇑(f b)) (hC : TestBound f C)
    (hP : 0 < P) (hQ : 0 < Q) (hj : 8*shellSize j ≤ farther (shellSize j))
    (hA : IsWindow A) (hi : Integrable (channel G Δ B (4*shellSize j*q) j f A i l a)) :
    |∫ p, channel G Δ B (4*shellSize j*q) j f A i l a p| ≤
      channelCost Δ P Q C f A i a * gain (shellSize j) := by
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi, channelCost, mul_assoc (∫ x, |component a (A x)|),
    ← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono hi.integral_prod_left.abs
    ((component_integrable hA a).abs.mul_const _) fun x => ?_)
  simp only [channel_sample, integral_const_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (sample_integral hr hΔ hΔ' hf hC hP hQ hj i x l) (abs_nonneg _)

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
