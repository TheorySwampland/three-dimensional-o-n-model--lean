module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Symmetry
import Mathlib.Tactic.Linarith

/-! Normalize polar readings by their wall price. A threshold on the
normalized curl suffices because the coarse transfer covers every
larger curl, including the case of zero price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Stress.Fixed Stress.Fixed.Construction.Mesh

variable {ν : Grid.Law} {s B δ C D a : ℝ} {V : Fin 3 → Observable}

structure Trial (ν : Grid.Law) (s : ℝ) (V : Fin 3 → Observable) : Prop where
  reading : ∀ i, Reading ν (s/2) (V i)
  polar : Polar V
  unit : m s V = 1

def Improves (ν : Grid.Law) (s B δ C : ℝ) (V : Fin 3 → Observable) : Prop :=
  ∃ Z, Reading ν (s/4) Z ∧ Scalar Z ∧ prediction Z ⌊s⌋₊ + m s (grad s Z) ≤ C ∧
    m (B*s) (V - grad s Z) ≤ B ^ (-4-4*δ)

def Splits (ν : Grid.Law) (s B δ C : ℝ) : Prop :=
  ∀ V, (∀ i, Reading ν (s/2) (V i)) → Polar V → ∀ e : ℝ, 0 ≤ e → Curled s V e →
    ∃ Z, Reading ν (s/4) Z ∧ Scalar Z ∧
      prediction Z ⌊s⌋₊ + m s (grad s Z) ≤ C * m s V ∧
      m (B*s) (V - grad s Z) ≤ B ^ (-4-4*δ) * m s V + C * e

theorem normalize (hV : ∀ i, Reading ν (s/2) (V i)) (hp : Polar V) (hm : 0 < m s V) :
    Trial ν s ((m s V)⁻¹ • V) := by
  refine ⟨fun i => (hV i).smul _, hp.smul _, ?_⟩
  rw [m_smul, abs_of_pos (inv_pos.mpr hm), inv_mul_cancel₀ hm.ne']

theorem Curled.mono {e e' : ℝ} (h : Curled s V e) (he : e ≤ e') : Curled s V e' :=
  fun f hf i j => (h f hf i j).trans he

theorem polar_of_trial (hD : ∀ V, (∀ i, Reading ν (s/2) (V i)) → m (B*s) V ≤ D * m s V)
    (h : ∀ V, Trial ν s V → m (B*s) V ≤ a)
    (V : Fin 3 → Observable) (hV : ∀ i, Reading ν (s/2) (V i)) (hp : Polar V) :
    m (B*s) V ≤ a * m s V := by
  rcases (m_nonneg s V).eq_or_lt with he | hm
  · simpa only [← he, mul_zero] using hD V hV
  have hx := h _ (normalize hV hp hm)
  rwa [m_smul, abs_of_pos (inv_pos.mpr hm), inv_mul_le_iff₀ hm, mul_comm (m s V)] at hx

private theorem zero_price (s : ℝ) : prediction 0 ⌊s⌋₊ = 0 := by
  simpa only [zero_smul, abs_zero, zero_mul] using prediction_smul 0 0 ⌊s⌋₊

theorem splits_of_trial (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hd : ∀ V, (∀ i, Reading ν (s/2) (V i)) → m (B*s) V ≤ D * m s V)
    (h : ∀ V, Trial ν s V → Curled s V C⁻¹ → Improves ν s B δ C V) :
    Splits ν s B δ (max C (D*C)) := by
  intro V hV hp e he hcurl
  have hm := m_nonneg s V
  have h₀ := hC.trans_le (le_max_left C (D*C))
  rcases le_or_gt (m s V) (C*e) with hlarge | hsmall
  · refine ⟨0,Reading.zero _ _, Scalar.zero, ?_, ?_⟩
    · rw [zero_price, grad_zero, m_zero, zero_add]
      exact mul_nonneg h₀.le hm
    rw [grad_zero, sub_zero]
    refine (hd V hV).trans ((mul_le_mul_of_nonneg_left hlarge hD.le).trans ?_)
    rw [← mul_assoc]
    exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_right ..) he)
  have hm' : 0 < m s V := lt_of_le_of_lt (mul_nonneg hC.le he) hsmall
  have hc : Curled s ((m s V)⁻¹ • V) C⁻¹ := by
    apply (hcurl.smul _).mono
    rw [abs_of_pos (inv_pos.mpr hm'), inv_mul_le_iff₀ hm', ← div_eq_mul_inv,
      le_div_iff₀ hC, mul_comm e]
    exact hsmall.le
  obtain ⟨Z,hZ,hσ,hz,hv⟩ := h _ (normalize hV hp hm') hc
  refine ⟨(m s V) • Z,hZ.smul _,hσ.smul _,?_,?_⟩
  · rw [prediction_smul, grad_smul, m_smul, abs_of_nonneg hm, ← mul_add, mul_comm]
    exact mul_le_mul_of_nonneg_right (hz.trans (le_max_left ..)) hm
  have hx : V - grad s (m s V • Z) = m s V • ((m s V)⁻¹ • V - grad s Z) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hm'.ne', one_smul, grad_smul]
  rw [hx, m_smul, abs_of_nonneg hm, mul_comm (m s V)]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hv hm) (mul_nonneg h₀.le he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
