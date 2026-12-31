module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Signal.Compare
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Beam.Wall
import Mathlib.Tactic

/-! At a wall all real source coefficients may have either sign.
The extra unit in the profile absorbs the imaginary mark. Both the
source mass and the initial two-point sum use this same profile. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Signal

open LeeYang MeasureTheory
open Response (Z avg curve)

variable {I : Type*} [Fintype I] {N : ℕ+} {a j k : Fin N} {H : (I → Spin N) → ℝ}

theorem wall (had : Admits a H) (haj : a ≠ j) {S : Finset I} {y : I}
    (hy : y ∈ S) (b : ℝ) {t : ℝ} (ht : |t| ≤ 1/4) (x : I) (k : Fin N) :
    ‖avg H (Beam.wall a j S b y t) (fun σ => (bias x k σ : ℂ)) - (mean H (bias x k) : ℂ)‖ ^ 2 ≤
      12 * (|b|+1)^2 * S.card * (∑ i ∈ S, mean H (fun σ => bias x a σ * bias i a σ)) := by
  classical
  obtain ⟨u,v,hu,hv,he,hf⟩ := Beam.split_wall (b := b) haj hy ht
  refine (coordinate had hu hv he (fun _ => by split <;> positivity)
    hf (wall_im a j S b y ht) x haj k).trans_eq ?_
  simp only [ite_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,
    nsmul_eq_mul,← Finset.mul_sum]
  ring

theorem bound (had : Admits a H) : Bound a H :=
  fun _ haj _ _ hy b _ ht x k => wall had haj hy b ht x k

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Signal
