module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange.Amplify

/-! State all four comparisons on the original probability space, without selecting a joint law of the four plans. -/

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

open Moderate (planar)
open Moderate.Coupling (Distinct)
variable {a b a' b' : Fin N} {A : Cost N D} {B : ℝ}

def high (u v : E → V) (J s : E → ℝ) (l : ℕ) (w : V → ℝ) :=
  p * tableGain u v J (fun e => 2^l * s e) w

def Cost.Pair (A : Cost N D) (u v : E → V) (J s : E → ℝ) (l : ℕ) (t B : ℝ)
    (a b a' b' : Fin N) : Prop :=
  expect (exchange u v J) (localRatio a b u v J 0 s)
    (fun σ => high u v J s l (fun i => planar a b (σ i))) ≤
  expect (exchange u v J) (localRatio a' b' u v J 0 s)
    (fun σ => A.replacement u v J s l t (fun i => planar a b (σ i))) + B

theorem moved (hn : Network u v J D) (P : Family N (Fin 5))
    (hh : ∀ a b a' b' : Fin N, Distinct a b a' b' → A.Pair u v J s l t B a b a' b') :
    A.Moved u v J s P l t B := by
  intro i hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := P.separate i 0 hi
  rw [same_gain hn.strength (P.ne 0) (P.ne i) u v s]
  exact (amplify hn (P.ne i) s l).trans (hh _ _ _ _ ⟨P.ne i,P.ne 0,h₁,h₂,h₃,h₄⟩)

theorem reduce (hn : Network u v J D) (P : Family N (Fin 5))
    (ht : 0 < t) (ht₁ : t ≤ 1/2) {C : ℝ} {i j : Fin N} (hij : i ≠ j)
    (hh : ∀ a b a' b' : Fin N, Distinct a b a' b' → A.Pair u v J s l t
      (slack * Large.gain u v J i j (exchange u v J) (fun e => 2*(p*(2^l*s e))) +
        C*t^power*Fintype.card V) a b a' b') :
    20*p*4^l * Large.gain u v J i j (exchange u v J) s ≤
      Real.log (familyRatio P u v J (exchange u v J) (fun _ e => 2*(p*(2^l*s e)))) +
        16*slack * Large.gain u v J i j (exchange u v J) (fun e => 2*(p*(2^l*s e))) +
          (16*C+8)*t^power*Fintype.card V := by
  have hu := (moved hn P hh).total hn ht ht₁
  rw [same_gain hn.strength (P.ne 0) hij u v s] at hu
  have h : t ≤ t^power := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht (by linarith : t ≤ 1)
      (by norm_num [Closure.power] : power ≤ 1)
  linarith only [hu,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (Fintype.card V) (α := ℝ))]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange
end
