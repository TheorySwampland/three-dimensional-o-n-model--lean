module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage.Weight

/-! Both squared prediction errors obey the same weighted estimate.
A threshold applied to either prediction therefore gives a fourth-power tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage

open Moderate Scan Precise
open Moderate.Variance (Tame tame_look tame_const)
open QuantumFieldTheory.SpinField.Critical.Charge (spinProj)
open scoped Classical

variable {N : ℕ+} {a b c : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  {hab : a ≠ b} {H : (Vertex T → Spin N) → ℝ} {P : Plan T R} {j : Fin R}

open Sweep (avg_add avg_mono avg_const_mul avg_const)

variable {M U z : ℝ} {F w : Table T R N}

def Limit (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (P : Plan T R) (j : Fin R)
    (U : ℝ) (F : Table T R N) : Prop :=
  ∀ w : Table T R N, Weight hab H P j w → w ≤ entrance hab H P j →
    avg H P (fun x ω σ => w x ω σ * F x ω σ ^ 2) ≤ U * Real.sqrt (avg H P w)

structure Moments (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (P : Plan T R) (j : Fin R)
    (c : Fin N) (M U : ℝ) : Prop extends Observation hab H P j c where
  nonneg : 0 ≤ U
  first : Limit hab H P j U (dev hab H P j M)
  second : Limit hab H P j U (Z hab H P j c)
  mean : avg H P (fun x ω σ => entrance hab H P j x ω σ * Z hab H P j c x ω σ) ≤ U

theorem moments {u v : ℝ} (hu : 0 < u) (o : Observation hab H P j c)
    (h : Sweep.Bounds hab H P j c M u v) : Moments hab H P j c M (Sweep.rate u v) := by
  refine ⟨o, mul_nonneg (Real.rpow_nonneg hu.le _) (Real.sqrt_nonneg _), ?_, h.second, h.mean⟩
  intro w hw hw'
  simp only [dev, sq_abs]
  exact h.first w hw hw'

theorem avg_nonneg (H : (Vertex T → Spin N) → ℝ) (hp : P.Valid)
    (hf : ∀ x ω σ, 0 ≤ F x ω σ) : 0 ≤ avg H P F :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun ω _ =>
      mul_nonneg (pathMass_nonneg (fun i => (hp.1 i).le) hp.2.1 ω)
        (Record.mean_nonneg (hf x ω)))

theorem weight_le [Nonempty T] (hH : Continuous H) (hp : P.Valid) (hw : Weight hab H P j w) :
    avg H P w ≤ 1 :=
  (avg_mono hH hp (weight_tame hw) (fun _ _ => tame_const 1) hw.le_one).trans_eq
    (avg_const P hH 1)

theorem sqrt_div {d : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ U) (hz : 0 < z)
    (h : z^2 * d ≤ U * Real.sqrt d) : Real.sqrt d ≤ U / z^2 := by
  rcases hd.eq_or_lt with he | hd'
  · rw [← he, Real.sqrt_zero]
    positivity
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hd')
  rwa [mul_comm (Real.sqrt d) _, mul_assoc, Real.mul_self_sqrt hd]

namespace Moments

variable (m : Moments hab H P j c M U)
include m

theorem tail_root (hF : Signal hab H P j F) (hf : Limit hab H P j U F) (hz : 0 < z) :
    Real.sqrt (avg H P (tail hab H P j F z)) ≤ U / z^2 := by
  have hw := tail_weight m.cont hF z
  have hu := hf _ hw (tail_le m.cont F z)
  refine sqrt_div (avg_nonneg H m.valid hw.nonneg) m.nonneg hz ?_
  rw [← avg_const_mul]
  refine le_trans ?_ hu
  apply avg_mono m.cont m.valid (fun x ω => (weight_tame hw x ω).const_mul (z^2))
    (fun x ω => tame_mul (weight_tame hw x ω) (hF.tame x ω).sq)
  intro x ω σ
  rw [mul_comm]
  by_cases ht : z ≤ F x ω σ
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le ht _) (hw.nonneg x ω σ)
  · simp [tail, ht]

theorem tail_avg (hF : Signal hab H P j F) (hf : Limit hab H P j U F) (hz : 0 < z) :
    avg H P (tail hab H P j F z) ≤ U^2 / z^4 := by
  have hd := avg_nonneg H m.valid (tail_weight m.cont hF z).nonneg
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) (m.tail_root hF hf hz) 2
  rw [Real.sq_sqrt hd, div_pow, ← pow_mul] at hh
  exact hh

end Moments

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage
end
