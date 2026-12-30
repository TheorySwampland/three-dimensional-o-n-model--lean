module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Radius
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact flux through a smooth lattice cutoff. The commutator of
a central difference with multiplication by the cutoff vanishes
where the cutoff is constant. All lengths here may be nonintegral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count

open Critical Stress.Fixed
open Construction.Displacement (step step_other step_self)
open QFTInfra.LatticeMaximalCorrelation (shift shift_sub shift_smul shift_shift)
open Selection.Observation.Estimate.Discrete (diff shift_sum)
open Rigid.Special.WallFilter (grad grad_apply)
open Rigid.Special.WallFilter.Lattice (pair pair_sum diff_support)

abbrev Table := Fin 3 → Fin 3 → Observable

def divergence (R : ℝ) (T : Table) (j : Fin 3) := ∑ i, grad R (T i j) i

def commutator (a : Spacing) (i : Fin 3) (f v : Site → ℝ) (z : Site) :=
  diff a i (fun x => f x * v x) z - f z * diff a i v z

def traction (a : Spacing) (n : ℕ) (f : Site → ℝ) (v : Fin 3 → Site → ℝ) (T : Table) :=
  ∑ j, ∑ i, pair (n+1) (commutator a i f (v j)) (T i j)

variable {n : ℕ} {f : Site → ℝ}

theorem commutator_eq (a : Spacing) (i : Fin 3) (f v : Site → ℝ) (z : Site) :
    commutator a i f v z = a.val⁻¹ / 2 *
      ((f (z + step i) - f z) * v (z + step i) - (f (z - step i) - f z) * v (z - step i)) := by
  unfold commutator diff
  ring

theorem pair_gradient (a : Spacing) (hf : ∀ z ∉ box n, f z = 0)
    (X : Observable) (i : Fin 3) :
    pair n f (grad a.val⁻¹ X i) = -pair (n+1) (diff a i f) X := by
  have hs : (Function.support f).Finite :=
    (box n).finite_toSet.subset fun z hz => Classical.byContradiction fun h => hz (hf z h)
  funext σ
  let Y (z : Site) := shift z X σ
  have h := (shift_sum a i hs Y).tsum_eq
  rw [tsum_eq_sum (s := box (n+1)) (fun z hz => by
    rw [diff_support _ _ hf le_rfl z hz,zero_mul]),
    tsum_eq_sum (s := box n) (fun z hz => by rw [hf z hz,zero_mul])] at h
  have hd (z : Site) : shift z (grad a.val⁻¹ X i) σ = diff a i Y z := by
    rw [grad_apply,shift_smul,shift_sub,shift_shift,shift_shift,diff,← sub_eq_add_neg]
    rfl
  simp only [pair,Pi.neg_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hd]
  simpa only [neg_neg] using congrArg Neg.neg h.symm

theorem balance (a : Spacing) (hf : ∀ z ∉ box n, f z = 0)
    (v : Fin 3 → Site → ℝ) (T : Table) :
    traction a n f v T =
      -(∑ j, pair n (fun z => f z * v j z) (divergence a.val⁻¹ T j)) -
      ∑ j, ∑ i, pair (n+1) (fun z => f z * diff a i (v j) z) (T i j) := by
  have he (j : Fin 3) (z : Site) (hz : z ∉ box n) : f z * v j z = 0 := by rw [hf z hz,zero_mul]
  have h₁ (i j : Fin 3) :
      pair (n+1) (commutator a i f (v j)) (T i j) =
        -pair n (fun z => f z * v j z) (grad a.val⁻¹ (T i j) i) -
          pair (n+1) (fun z => f z * diff a i (v j) z) (T i j) := by
    rw [pair_gradient a (f := fun z => f z * v j z) (he j),neg_neg]
    simp only [pair,commutator,sub_smul,Finset.sum_sub_distrib]
  simp only [traction,h₁,Finset.sum_sub_distrib,Finset.sum_neg_distrib,divergence,pair_sum]

theorem diff_dilation (a : Spacing) (i j : Fin 3) (z : Site) :
    diff a i (dilation a.val⁻¹ j) z = if i = j then 1 else 0 := by
  have hp : 0 < a.val := a.property
  by_cases h : i = j
  · subst j
    simp only [diff,dilation,Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub,
      step_self,Int.cast_one,ite_true,div_inv_eq_mul]
    field_simp
    ring
  simp only [diff,dilation,Pi.add_apply,Pi.sub_apply,step_other h,add_zero,sub_zero,sub_self,
    mul_zero,ite_eq_right h]

theorem dilation_flux (a : Spacing) (hf : ∀ z ∉ box n, f z = 0) (T : Table) :
    traction a n f (dilation a.val⁻¹) T =
      flux n f (dilation a.val⁻¹) (divergence a.val⁻¹ T) (∑ i, T i i) := by
  have he (j : Fin 3) :
      ∑ i, pair (n+1) (fun z => f z * diff a i (dilation a.val⁻¹ j) z) (T i j) =
        pair n f (T j j) := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp only [diff_dilation,ite_true,mul_one]
      exact (extend_pair hf (Nat.le_succ _) _).symm
    intro i _ hi
    simp only [diff_dilation,ite_eq_right hi,mul_zero,pair,zero_smul,Finset.sum_const_zero]
  rw [balance a hf,flux,pair_sum]
  simp only [he]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count
end
