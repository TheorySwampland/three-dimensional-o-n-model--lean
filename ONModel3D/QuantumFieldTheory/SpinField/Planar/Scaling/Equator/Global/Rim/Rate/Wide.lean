module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Decay.Log
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Coefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Three successive enlargements keep the original test fixed.
At the final scale the narrow opening covers the test. All auxiliary
readings, including the tips, use the narrow bound from the outset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate

open Real

variable {κ c C D q₀ B : ℝ}

private theorem enlargement (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hq : 0 < q₀) (hqc : 2*q₀ ≤ c) (hB : 0 ≤ B) (h₁ : q₀ ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ F : ℝ → ℝ → ℝ → ℝ, Expansion F κ c C D q₀ →
      Quarter F (1/8) q₀ B → ∀ r w q, 0 < r → 0 < w → w ≤ κ*r → 0 < q → q ≤ q₀ →
        F r w (q*r) ≤ F (2*r) w (q*r) + M*q^(1/4:ℝ) := by
  obtain ⟨L,hL,hl⟩ := log_power (by norm_num : (1/4:ℝ) < 1)
  let A := B*q₀^(1/4:ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨4*B*(2/c)^(1/4:ℝ)*q₀^(1/4:ℝ) + C*L*(D+A),by positivity,?_⟩
  intro F he hn r w q hr hw hw' hp hq'
  have hg (u : ℝ) (hu : 0 < u) (_ : u ≤ r) : F u (u/8) (q₀*u) ≤ A := by
    rw [show u/8 = (1/8)*u by ring]
    exact hn u _ hu hq le_rfl
  have ht := hn (c*r) (2/c*q^2) (by positivity) (by positivity) (tip_ratio hc hp hq' hqc)
  rw [tip_scale hc,show (1/8)*(c*r) = c*r/8 by ring] at ht
  have hu := (min_le_left _ (D*q^4*r^2)).trans
    (ht.trans (mul_le_mul_of_nonneg_left (tip_power hc hp hq') hB))
  have hz := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hl q hp (hq'.trans h₁)) hC) (add_nonneg hD hA)
  linarith only [he r w q A hr hw hw' hp hq' hA hg,hu,hz]

theorem wide (hk : (1:ℝ)/8 ≤ κ) (hκ : κ < 1) (hc : 0 < c) (hu : c ≤ 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : 0 < q₀) (hqc : 2*q₀ ≤ c) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ F : ℝ → ℝ → ℝ → ℝ, Ordered F → Expansion F κ c C D q₀ →
      Quarter F (1/8) q₀ B → Quarter F κ q₀ K := by
  have h₁ : q₀ ≤ 1 := by linarith
  obtain ⟨M,hM,hm⟩ := enlargement (κ := κ) hc hC hD hq hqc hB h₁
  refine ⟨B+3*M,by positivity,?_⟩
  intro F ho he hn r q hr hp hq'
  have hk' : 0 < κ := by linarith
  have hw := mul_pos hk' hr
  have hw' := mul_le_of_le_one_left hr.le hκ.le
  have cost (u t : ℝ) (hu : r ≤ u) (ht : 0 < t) (ht' : t ≤ q) (heq : t*u = q*r) :
      F u (κ*r) (q*r) ≤ F (2*u) (κ*r) (q*r) + M*q^(1/4:ℝ) := by
    have h := hm F he hn u (κ*r) t (hr.trans_le hu) hw
      (mul_le_mul_of_nonneg_left hu hk'.le) ht (ht'.trans hq')
    rw [heq] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (rpow_le_rpow ht.le ht' (by norm_num)) hM))
  have h₀ := cost r q le_rfl hp le_rfl rfl
  have h₂ := cost (2*r) (q/2) (by linarith) (by positivity) (by linarith) (by ring)
  have h₄ := cost (4*r) (q/4) (by linarith) (by positivity) (by linarith) (by ring)
  rw [show 2*(2*r) = 4*r by ring] at h₂
  rw [show 2*(4*r) = 8*r by ring] at h₄
  have h₈ := hn (8*r) (q/8) (by positivity) (by positivity) (by linarith)
  rw [show (1/8)*(8*r) = r by ring,show q/8*(8*r) = q*r by ring] at h₈
  have hqr := mul_le_of_le_one_left hr.le (hq'.trans h₁)
  have hlast := ho (8*r) (κ*r) r (q*r) (q*r) (by positivity) hw hw' (by linarith)
    (by positivity) le_rfl (by linarith)
  have ht := mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity : 0 ≤ q/8)
    (by linarith : q/8 ≤ q) (by norm_num : (0:ℝ) ≤ 1/4)) hB
  linarith only [h₀,h₂,h₄,hlast,h₈,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate
end
