module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Arc.Convolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Series
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! Substitution of a monomial arc in the pulled-back one-form. Each
weighted degree is a finite sum even when different monomials give
the same power of the parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter Finsupp
open scoped Topology

variable {ι : Type*} {w : ι → ℕ} {v : ι → ℝ}

def powerArc (w : ι → ℕ) (v : ι → ℝ) (t : ℝ) : ι → ℝ := fun i => t ^ w i * v i

theorem powerArc_zero (hw : ∀ i, 0 < w i) (v : ι → ℝ) : powerArc w v 0 = 0 := by
  ext i
  simp [powerArc, zero_pow (hw i).ne']

variable [Fintype ι]

theorem powerArc_analytic (w : ι → ℕ) (v : ι → ℝ) (t : ℝ) :
    AnalyticAt ℝ (powerArc w v) t := by
  exact AnalyticAt.pi (f := fun i (x : ℝ) => x ^ w i * v i)
    (fun i => (analyticAt_id.pow _).mul analyticAt_const)

theorem mono_powerArc (β : ι →₀ ℕ) (w : ι → ℕ) (v : ι → ℝ) (t : ℝ) :
    mono β (powerArc w v t) = t ^ weight w β * mono β v := by
  simp only [mono, powerArc, mul_pow, ← pow_mul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, weight_eq_sum, smul_eq_mul]
  simp only [mul_comm (w _) (β _)]

variable [DecidableEq ι]

theorem powerArc_velocity (hw : ∀ i, 0 < w i) (v : ι → ℝ) (t : ℝ) :
    t • deriv (powerArc w v) t = ∑ i, w i • direction (powerArc w v t) i := by
  have hd : HasDerivAt (powerArc w v)
      (fun i => ((w i : ℝ) * t ^ (w i - 1)) * v i) t :=
    hasDerivAt_pi.mpr (fun i => (hasDerivAt_pow (w i) t).mul_const (v i))
  rw [hd.deriv]
  ext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp only [Pi.smul_apply, smul_eq_mul, direction, Pi.single_eq_same, powerArc, nsmul_eq_mul]
    have he : t ^ (w i - 1) * t = t ^ w i := by
      rw [← pow_succ, Nat.sub_add_cancel (hw i)]
    rw [← he]
    ring
  · intro j _ hj
    simp [direction, hj.symm]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r : ℝ} {C : ι → (ι →₀ ℕ) → E} {Ω : (ι → ℝ) → (ι → ℝ) →L[ℝ] E}

theorem Convergent.arc_expansion (hs : Convergent Ω C r)
    (hw : ∀ i, 0 < w i) (v : ι → ℝ) :
    Expands (fun t => Ω (powerArc w v t) (t • deriv (powerArc w v) t)) (arc C w hw v) := by
  have hv := (powerArc_analytic w v 0).continuousAt.norm.tendsto
  rw [powerArc_zero hw, norm_zero] at hv
  filter_upwards [hv.eventually_le_const hs.radius] with t ht
  have hx : HasSum (fun β => mono β (powerArc w v t) • ∑ i, w i • C i β)
      (Ω (powerArc w v t) (t • deriv (powerArc w v) t)) := by
    rw [powerArc_velocity hw, map_sum]
    simp only [map_nsmul, Finset.smul_sum]
    apply hasSum_sum
    intro i _
    exact ((hs.expansion i _ ht).const_smul (w i)).congr_fun fun β => smul_comm _ _ _
  let S := fun k => (finite_of_nat_weight_eq w (fun i => (hw i).ne') k).toFinset
  have hS (k : ℕ) (β : ι →₀ ℕ) : β ∈ S k ↔ weight w β = k := by simp [S]
  refine (group_degree hx (weight w) S hS).congr_fun fun k => ?_
  rw [arc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [mono_powerArc, (hS k β).mp hβ, mul_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
