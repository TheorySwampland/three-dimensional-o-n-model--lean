module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Triangular
import Mathlib.Tactic.Positivity

/-! Triangularity passes to the projected child average by
linearity of the filtration. This yields a single correction
for all child positions, stable under displacement errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Finset

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C b D γ r a : ℝ} {M : ℕ}

variable {I : Type*} [Fintype I] {K η : ℝ} {k : ℕ}

def mean (b : ℝ) (T : I → U →L[ℝ] E) : U →L[ℝ] E :=
  (b^3:ℝ)⁻¹ • ∑ i, T i

theorem mean_apply (T : I → U →L[ℝ] E) (x : U) :
    mean b T x = (b^3:ℝ)⁻¹ • ∑ i, T i x := by
  rw [mean,_root_.smul_apply,_root_.sum_apply]

variable (hb : 0 < b) (hI : (Fintype.card I : ℝ) = b^3)

include hb hI in
theorem mean_le (f : I → U) {c : ℝ} (hf : ∀ i, ‖f i‖ ≤ c) :
    ‖(b^3:ℝ)⁻¹ • ∑ i, f i‖ ≤ c := by
  have hh := (norm_sum_le _ _).trans (sum_le_sum (s := univ) fun i _ => hf i)
  rw [sum_const,card_univ,nsmul_eq_mul,hI] at hh
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (b^3:ℝ)⁻¹)).trans_eq
    (inv_mul_cancel_left₀ (by positivity) _)

variable (P : E →L[ℝ] U) (T : I → U →L[ℝ] E)
include hb hI

theorem diff_mean (x : U) :
    x-P (mean b T x) = (b^3:ℝ)⁻¹ • ∑ i, (x-P (T i x)) := by
  rw [mean_apply,map_smul,map_sum,sum_sub_distrib,sum_const,card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ,hI,smul_sub,inv_smul_smul₀ (by positivity)]

theorem mean_pow (F : ℕ → Submodule ℝ U) (h₀ : F 0 = ⊤) (hk : F k = ⊥)
    (h : ∀ i, ∀ j < k, ∀ x ∈ F j, x-P (T i x) ∈ F (j+1)) :
    (1 - P.comp (mean b T))^k = 0 := by
  refine nilpotent F h₀ hk fun j hj x hx => ?_
  change x-P (mean b T x) ∈ _
  rw [diff_mean hb hI]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => h i j hj x hx)

theorem average [CompleteSpace U]
    (F : ℕ → Submodule ℝ U) (h₀ : F 0 = ⊤) (hk : F k = ⊥)
    (h : ∀ i, ∀ j < k, ∀ x ∈ F j, x-P (T i x) ∈ F (j+1))
    (hK : 0 ≤ K) (hn : ∀ i x, ‖x-P (T i x)‖ ≤ K*‖x‖)
    (T' : I → U →L[ℝ] E) (hη : 0 ≤ η) (hsmall : η*total k K ≤ 1/2)
    (he : ∀ i x, ‖P (T i x)-P (T' i x)‖ ≤ η*‖x‖) :
    ∃ W : U →L[ℝ] U, (∀ x, P ((b^3:ℝ)⁻¹ • ∑ i, T' i (W x)) = x) ∧
      ‖W‖ ≤ 2*total k K := by
  have hd (x : U) : ‖P (mean b T x)-P (mean b T' x)‖ ≤ η*‖x‖ := by
    rw [mean_apply,mean_apply,map_smul,map_smul,map_sum,map_sum,← smul_sub,← sum_sub_distrib]
    exact mean_le hb hI _ (fun i => he i x)
  have hu (x : U) : ‖x-P (mean b T x)‖ ≤ K*‖x‖ := by
    rw [diff_mean hb hI]
    exact mean_le hb hI _ (fun i => hn i x)
  obtain ⟨W,hw,hw'⟩ := correction (D₁ := P.comp (mean b T')) (mean_pow hb hI P T F h₀ hk h)
    hu hK hη hsmall hd
  exact ⟨W,fun x => by rw [← mean_apply]; exact hw x,hw'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
