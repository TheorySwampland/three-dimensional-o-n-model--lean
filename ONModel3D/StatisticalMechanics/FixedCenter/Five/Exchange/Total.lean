module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange.Trial

/-! Four transfers to the first plane suffice for the simultaneous five-plane comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange

open Filter MeasureTheory LeeYang PhaseDiagram Finset
open LayerBridge.Capacity (exchange mean_add mean_sub mean_const_mul mean_neg mean_const mean_mono continuous_exchange)
open Large.Plane
open Moderate.Exchange
open Closure (q p slack power)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {H ρ F G : (V → Spin N) → ℝ} {u v : E → V} {J s : E → ℝ}
  {c D ε Λ : ℝ}

variable {P : Family N (Fin 5)}

variable [DecidableEq V] {l : ℕ} {t : ℝ}

def Cost.Moved (A : Cost N D) (u v : E → V) (J s : E → ℝ)
    (P : Family N (Fin 5)) (l : ℕ) (t B : ℝ) : Prop :=
  ∀ i : Fin 5, i ≠ 0 →
    p * 4^l * Large.gain u v J (P.first 0) (P.second 0) (exchange u v J) s ≤
      expect (exchange u v J) (tilt u v J s P)
        (fun σ => A.replacement u v J s l t (radii P i σ)) + B

theorem log_small (ht : 0 < t) (ht₁ : t ≤ 1/2) : -(2*t) ≤ Real.log (1-t) := by
  have ht' : 0 < 1-t := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr ht')
  rw [Real.log_inv] at hl
  have he : (1-t)⁻¹ ≤ 2*t + 1 := (inv_le_iff_one_le_mul₀ ht').mpr (by nlinarith)
  linarith

theorem Cost.Moved.total {A : Cost N D} {B : ℝ} (h : A.Moved u v J s P l t B)
    (hn : Network u v J D) (ht : 0 < t) (ht₁ : t ≤ 1/2) :
    20*p*4^l * Large.gain u v J (P.first 0) (P.second 0) (exchange u v J) s ≤
      Real.log (familyRatio P u v J (exchange u v J) (fun _ e => 2*(p*(2^l*s e)))) +
        16*B + 8*t*Fintype.card V := by
  have h₀ := A.control hn ht (by linarith) P s l
  have h₁ := log_double (u := u) (v := v) hn.strength P (fun e => p*(2^l*s e))

  have h₂ := mul_le_mul_of_nonneg_left (log_small ht ht₁) (Nat.cast_nonneg (Fintype.card V) (α := ℝ))
  have h₃ := sum_le_sum (s := univ.erase (0 : Fin 5)) fun i hi => h i (mem_erase.mp hi).1
  rw [sum_const,sum_add_distrib,sum_const,show #(univ.erase (0 : Fin 5)) = 4 by simp,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat] at h₃
  linarith only [h₀,h₁,h₂,h₃]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange
end
