module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Exchange.Trial
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange.Amplify

/-! Add the three transfer bounds with the first plane held fixed, then
double the simultaneous rotation. The sum uses only the common tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Exchange

open Finset
open LayerBridge.Capacity (exchange)
open Large.Plane
open Moderate.Exchange (radii)
open Moderate.Coupling (Distinct)
open Five (Network)
open Five.Closure (p slack)
open Five.Exchange (Cost expect log_small same_gain)
open Closure (power)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J s : E → ℝ} {D t B : ℝ} {l : ℕ} {A : Cost N D}

theorem total (hn : Network u v J D) (P : Family N (Fin 4)) (ht : 0 < t) (ht₁ : t ≤ 1/2)
    (hh : ∀ a b a' b' : Fin N, Distinct a b a' b' → Pair A u v J s l t B a b a' b') :
    16*p*4^l * Large.gain u v J (P.first 0) (P.second 0) (exchange u v J) s ≤
      Real.log (familyRatio P u v J (exchange u v J) (fun _ e => 2*(p*(2^l*s e)))) +
        12*B + 8*t*Fintype.card V := by
  have moved (i : Fin 4) (hi : i ≠ 0) :
      p * 4^l * Large.gain u v J (P.first 0) (P.second 0) (exchange u v J) s ≤
        expect (exchange u v J) (tilt u v J s P 0)
          (fun σ => A.replacement u v J s l t (radii P i σ)) + B := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := P.separate i 0 hi
    rw [same_gain hn.strength (P.ne 0) (P.ne i) u v s]
    exact hh _ _ _ _ ⟨P.ne i, P.ne 0, h₁, h₂, h₃, h₄⟩
  have h₀ := control A hn (by simp) ht (by linarith) P 0 s l
  have h₁ := log_double (u := u) (v := v) hn.strength P (fun e => p*(2^l*s e))
  have h₂ := mul_le_mul_of_nonneg_left (log_small ht ht₁) (Nat.cast_nonneg (Fintype.card V) (α := ℝ))
  have h₃ := sum_le_sum (s := univ.erase (0 : Fin 4)) fun i hi => moved i (mem_erase.mp hi).1
  rw [sum_const, sum_add_distrib, sum_const, show #(univ.erase (0 : Fin 4)) = 3 by simp,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h₃
  linarith only [h₀, h₁, h₂, h₃]

theorem reduce (hn : Network u v J D) (P : Family N (Fin 4))
    (ht : 0 < t) (ht₁ : t ≤ 1/2) {C : ℝ} {i j : Fin N} (hij : i ≠ j)
    (hh : ∀ a b a' b' : Fin N, Distinct a b a' b' → Pair A u v J s l t
      (slack * Large.gain u v J i j (exchange u v J) (fun e => 2*(p*(2^l*s e))) +
        C*t^power*Fintype.card V) a b a' b') :
    16*p*4^l * Large.gain u v J i j (exchange u v J) s ≤
      Real.log (familyRatio P u v J (exchange u v J) (fun _ e => 2*(p*(2^l*s e)))) +
        12*slack * Large.gain u v J i j (exchange u v J) (fun e => 2*(p*(2^l*s e))) +
          (12*C+8)*t^power*Fintype.card V := by
  have hu := total hn P ht ht₁ hh
  rw [same_gain hn.strength (P.ne 0) hij u v s] at hu
  have h : t ≤ t^power := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht (by linarith : t ≤ 1)
      (by norm_num [Closure.power] : power ≤ 1)
  linarith only [hu, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (Fintype.card V) (α := ℝ))]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Exchange
end
