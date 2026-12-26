module

public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Ends
public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Feature
import Mathlib.Tactic

/-! Positivity of the joint transfer for arbitrary positive waiting
times, including odd times. The constant function is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab

open Filter MeasureTheory Stationary
open FixedCenter.Large
open scoped Topology ComplexConjugate InnerProductSpace

variable {N L : ℕ+} {β : ℝ} {m n k d a u : ℕ}

theorem hermitian_link (N L : ℕ+) (β : ℝ) (m u : ℕ) :
    Charge.Hermitian (link N L β m u) := by
  intro s t
  simp only [link, ContinuousMap.coe_mk, join, Complex.conj_ofReal]
  rw [P_symm β u (s 0), P_symm β u (s (Fin.last _))]

theorem positive_one (N L : ℕ+) (hβ : 0 ≤ β) (m : ℕ) :
    Charge.Positive (base N L β m) (Charge.op (base N L β m) (link N L β m 1)) where
  symm := (hermitian_link N L β m 1).dot_op_left
  nonneg f := by
    have h : star (factor N L β m) = factor N L β m := by
      apply ContinuousMap.ext
      intro s
      exact Complex.conj_ofReal _
    rw [dress_link hβ, Charge.dot_dress, h]
    exact (Charge.positive_gram _).nonneg _

theorem link_succ (N L : ℕ+) (β : ℝ) (hm : 0 < m) (hu : 0 < u) :
    link N L β m (u+1) =
      FixedCenter.Large.Cylinder.comp (base N L β m) (link N L β m u) (link N L β m 1) := by
  refine ContinuousMap.ext fun ⟨s,t⟩ => ?_
  rw [FixedCenter.Large.Cylinder.comp_apply]
  simp only [link, ContinuousMap.coe_mk, join_add β hm hu Nat.one_pos,
    ← integral_complex_ofReal, Complex.ofReal_mul]

theorem link_power (N L : ℕ+) (β : ℝ) (hm : 0 < m) (hu : 0 < u) :
    Charge.op (base N L β m) (link N L β m u) =
      (Charge.op (base N L β m) (link N L β m 1))^u := by
  induction u, hu using Nat.le_induction with
  | base => rw [pow_one]
  | succ u hu ih =>
    rw [link_succ N L β hm hu, pow_succ, ← ih]
    apply ContinuousLinearMap.ext
    intro f
    exact FixedCenter.Large.Cylinder.act_comp (base N L β m)
      (link N L β m u) (link N L β m 1) f

theorem positive_link (N L : ℕ+) (hβ : 0 ≤ β) (hm : 0 < m) (hu : 0 < u) :
    Charge.Positive (base N L β m) (Charge.op (base N L β m) (link N L β m u)) := by
  rw [link_power N L β hm hu]
  exact (positive_one N L hβ m).pow u

theorem constant_link (N L : ℕ+) (β : ℝ) (hm : 0 < m) (hu : 0 < u) :
    Charge.op (base N L β m) (link N L β m u) 1 = 1 := by
  apply ContinuousMap.ext
  intro s
  simp only [Charge.op_apply, link, ContinuousMap.coe_mk, ContinuousMap.one_apply, mul_one,
    integral_complex_ofReal, integral_join β hm hu, Complex.ofReal_one]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab
end
