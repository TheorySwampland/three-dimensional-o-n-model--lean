module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Secant
public import ONModel3D.StatisticalMechanics.ExternalField.Limit.Sum
public import Mathlib.Data.ZMod.ValMinAbs

/-! A nearest lift of the transverse square, with a uniform first exponential moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

variable {M : ℕ} {c : ℝ}

def site (m : ℕ) (a b : ℤ) : Site := ![m,a,b]

def nearest (x : Square L) := site 0 (x 0).valMinAbs (x 1).valMinAbs

theorem nearest_injective (L : ℕ+) : Function.Injective (nearest (L := L)) := by
  intro x y he
  funext i
  apply ZMod.injective_valMinAbs
  fin_cases i
  · exact congrFun he 1
  · exact congrFun he 2

theorem radius_le (x : Square L) (i : Fin 2) : (x i).valMinAbs.natAbs ≤ radius x := by
  rw [ZMod.valMinAbs_natAbs_eq_min,radius]
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem length_le (x : Square L) : ExternalField.length (nearest x) ≤ 2 * radius x := by
  have h (i : Fin 2) : |((x i).valMinAbs : ℝ)| ≤ radius x := by
    have ht : (|(x i).valMinAbs| : ℤ) ≤ radius x := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast radius_le x i
    exact_mod_cast ht
  simp [ExternalField.length,nearest,site,Fin.sum_univ_succ]
  linarith only [h 0,h 1]

def decaySum (c : ℝ) :=
  (2/c) * ∑' z : Site, Real.exp (-(c/4 * ExternalField.length z))

theorem decaySum_nonneg (hc : 0 < c) : 0 ≤ decaySum c :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ => (Real.exp_pos _).le)

theorem radius_decay (L : ℕ+) (hc : 0 < c) :
    (∑ x : Square L, (radius x : ℝ) * Real.exp (-c * radius x)) ≤ decaySum c := by
  classical
  let f (z : Site) := Real.exp (-(c/4 * ExternalField.length z))
  have hf : Summable f := ExternalField.Limit.summable_exp_length (by positivity)
  have hi : (∑ x : Square L, f (nearest x)) ≤ ∑' z, f z := by
    rw [← Finset.sum_image (nearest_injective L).injOn]
    exact hf.sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2/c))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hp : (radius x : ℝ) ≤ (2/c) * Real.exp (c/2 * radius x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith only [Real.add_one_le_exp (c/2*radius x)]
  refine le_trans (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le) ?_
  rw [mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left (length_le x) hc.le]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
