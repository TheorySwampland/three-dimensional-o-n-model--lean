module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Scale

/-! Geometric bound on one scalar magnetic test, one tensor mode and
one marked leg after the spectator variables are integrated. -/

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

def fixedCost (Δ P C : ℝ) (f : Fin (n+1) → SpinTest 2) (i : Fin (n+1)) : ℝ :=
  C^(n+1) * P * (2*cellCost Δ (supports f) i i + doubleCost Δ f i)

def movingCost (Δ Q C : ℝ) (f : Fin (n+1) → SpinTest 2) (i : Fin (n+1)) : ℝ :=
  C^(n+1) * Q * |orbitCost Δ (supports f) i|

theorem fixedCost_nonneg (hP : 0 < P) (hC : 0 < C) (Δ : ℝ)
    (f : Fin (n+1) → SpinTest 2) (i : Fin (n+1)) : 0 ≤ fixedCost Δ P C f i :=
  mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (by norm_num) (cellCost_nonneg _ _ _ _)) (doubleCost_nonneg _ _ _))

theorem movingCost_nonneg (hQ : 0 < Q) (hC : 0 < C) (Δ : ℝ)
    (f : Fin (n+1) → SpinTest 2) (i : Fin (n+1)) : 0 ≤ movingCost Δ Q C f i := by
  unfold movingCost
  positivity

theorem errorMajorant_integral (hΔ : 0 < Δ) (hΔ' : Δ < 3/4)
    (hf : ∀ b, HasCompactSupport ⇑(f b)) (i : Fin (n+1)) (x : Point 2)
    (hC : 0 < C) (hP : 0 < P) (hu : 0 < u) (hu' : u ≤ 1) :
    Integrable (errorMajorant Δ P C f i x u (farther u)) ∧
      (∫ y, errorMajorant Δ P C f i x u (farther u) y) ≤
        fixedCost Δ P C f i * gain u := by
  obtain ⟨hi,he⟩ := magneticMajorant_integral hΔ (by linarith) hf i x hu
    (farther_pos hu) (farther_le hu hu')
  refine ⟨hi.const_mul _, ?_⟩
  unfold errorMajorant
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ C^(n+1) * (P / u^3))).trans ?_
  rw [← mul_assoc, mul_assoc (C^(n+1)), div_mul_cancel₀ _ (pow_pos hu 3).ne']
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (size_le_gain hu hu') (by norm_num : (0:ℝ) ≤ 2))
      (cellCost_nonneg _ _ _ _))
    (mul_le_mul_of_nonneg_right (pair_gain hΔ' hu hu') (doubleCost_nonneg _ _ _)))
    (by positivity)).trans_eq ?_
  unfold fixedCost
  ring

theorem signalMajorant_integral (hΔ : 0 < Δ) (hΔ' : Δ < 3/4)
    (hf : ∀ b, HasCompactSupport ⇑(f b)) (i : Fin (n+1)) (x : Point 2)
    (hC : 0 < C) (hQ : 0 < Q) (hu : 0 < u) (hu' : u ≤ 1) :
    Integrable (signalMajorant Δ Q C f i x u (farther u)) ∧
      (∫ y, signalMajorant Δ Q C f i x u (farther u) y) ≤
        movingCost Δ Q C f i * gain u := by
  obtain ⟨hi,he⟩ := orbitMajorant_integral i hΔ (by linarith) (supports_finite hf)
    (supports_measurable hf) hu x
  refine ⟨hi.const_mul _, ?_⟩
  have hp := farther_pos hu
  unfold signalMajorant
  rw [integral_const_mul]
  have he' := he.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_pos hu 3).le)
  refine (mul_le_mul_of_nonneg_left he' (by positivity :
    0 ≤ C^(n+1) * (Q * (u ^ (-(Δ+3)) * (u/farther u) ^ (4/5:ℝ))))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (signal_gain hΔ' hu hu')
    (movingCost_nonneg hQ hC Δ f i))
  unfold movingCost
  exact le_of_eq (by ring)

theorem sample_integral (hr : Control G Δ B n a P Q q)
    (hΔ : 0 < Δ) (hΔ' : Δ < 3/4) (hf : ∀ b, HasCompactSupport ⇑(f b)) (hC : TestBound f C)
    (hP : 0 < P) (hQ : 0 < Q) (hj : 8*shellSize j ≤ farther (shellSize j))
    (i : Fin (n+1)) (x : Point 2) (l : Fin (n+1) → Fin 2) :
    |∫ y, sample G Δ B q a j f x i l y| ≤
      (fixedCost Δ P C f i + movingCost Δ Q C f i) * gain (shellSize j) := by
  obtain ⟨he, heb⟩ := errorMajorant_integral hΔ hΔ' hf i x hC.pos hP (shellSize_pos j)
    (shellSize_le_one j)
  obtain ⟨hs, hsb⟩ := signalMajorant_integral hΔ hΔ' hf i x hC.pos hQ (shellSize_pos j)
    (shellSize_le_one j)
  rw [add_mul]
  exact (sample_integral_le hr hP hQ hC hj i x l he hs).trans (add_le_add heb hsb)

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
