module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The smoothed spatial move is Lipschitz in the displacement
measured in physical coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

theorem move_bound (i : Fin 2) (b : Bool) (k l : ℕ) (hl : 8 ≤ l) :
    ‖(1-(turn hν i b)^k) * (Light.Plane.step hν)^l‖ ≤ 65536 * (k:ℝ) / (l:ℝ) := by
  let N := l/8
  have hN : 0 < N := Nat.div_pos hl (by decide)
  have hn : 8*N*1 ≤ l := by
    simpa only [Nat.mul_one,N,Nat.mul_comm 8] using Nat.div_mul_le_self l 8
  have hlpos : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hden : (l:ℝ) ≤ 8*((N:ℝ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ l (by decide : 0 < (8:ℕ))).le
  have hfrac : (8192:ℝ)/((N:ℝ)+1) ≤ 65536/(l:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hlpos).mpr
    linarith only [hden]
  have hpow : (Light.Plane.step hν)^(8*N) = (Light.Plane.forward hν)^(2*(8*N)) := by
    simpa only [pow_two,Light.Plane.step] using (pow_mul (Light.Plane.forward hν) 2 (8*N)).symm
  have hspread := spread_power (turn_norm hν i b) (Light.Plane.step_norm hν) (turn_step hν i b)
    k (8*N) 1 l hn
  simp only [pow_one,hpow] at hspread
  refine hspread.trans ?_
  exact (mul_le_mul_of_nonneg_left ((turn_bound hν i b N hN).trans hfrac)
    (Nat.cast_nonneg k)).trans_eq (by ring)

theorem move_lipschitz (i : Fin 2) (b : Bool) {U : Ultrafilter ℕ} {t : ℕ → ℝ}
    (ht : Tendsto t U atTop) {s C : ℝ} (hs : 0 < s) (hc : 0 ≤ C)
    {p : ℕ → ℕ} (hp : ∀ᶠ n in U, (p n:ℝ) ≤ C * Real.exp (t n)) :
    ‖(1-move hν U i b p) * smooth hν U (Light.Plane.count t s)‖ ≤ 262144 * C / s := by
  let l := Light.Plane.count t s
  have hrows : ∀ᶠ n in U, ‖(1-(turn hν i b)^(p n))^1 * (Light.Plane.step hν)^(l n)‖ ≤
      262144 * C / s := by
    filter_upwards [hp,(count_limit ht hs).eventually_ge_atTop 8] with n hn hl
    change 8 ≤ l n at hl
    have hpos : (0:ℝ) < l n := by exact_mod_cast (show 0 < l n by omega)
    have h₁ : (1:ℝ) ≤ l n := by exact_mod_cast (show 1 ≤ l n by omega)
    have hf : Real.exp (t n) / 2 * s < (l n:ℝ) + 1 := Nat.lt_floor_add_one _
    have hlower : Real.exp (t n) * s / 4 ≤ (l n:ℝ) := by linarith only [hf,h₁]
    rw [pow_one]
    refine (move_bound hν i b (p n) (l n) hl).trans ?_
    apply (div_le_div_iff₀ hpos hs).mpr
    have hps := mul_le_mul_of_nonneg_right hn hs.le
    have hCs := mul_le_mul_of_nonneg_left hlower hc
    nlinarith only [hps,hCs]
  have h := raiseTo_difference U (turn hν i b) (turn_norm hν i b)
    (Light.Plane.step hν) (Light.Plane.step_norm hν) p l 1 (by positivity) hrows
  simpa only [pow_one,move,smooth,l] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray
end
