module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Response

/-! Positive centered angle responses on a free row. Finite
nonnegative mixtures are allowed at either endpoint. The insertion
has arbitrary real coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY (Charge)
open NonGaussian.Dipole (corr corr_inv)
open scoped Topology

abbrev Word := Charge Site
variable {ν : Collision.State} {v w : Word → ℝ}
    {I : Type} [Fintype I]

def difference (ν : Collision.State) (P : Word) : Word → ℝ :=
  pair ν P - corr ν P • corr ν

structure Angular (ν : Collision.State) (v : Word → ℝ) : Prop where
  unit : v 1 = 0
  positive : ∀ L : (Word → ℝ) →ₗ[ℝ] ℝ, L (corr ν) = 0 →
    (∀ P, 0 ≤ L (pair ν P)) → 0 ≤ L v

namespace Angular

theorem single (ν : Collision.State) (P : Word) : Angular ν (difference ν P) := by
  constructor
  · simp [difference,pair,Compute.pair]
  intro L hl h
  simp only [difference,map_sub,map_smul,hl,smul_eq_mul,mul_zero,sub_zero]
  exact h P

theorem smul (h : Angular ν v) {a : ℝ} (ha : 0 ≤ a) : Angular ν (a • v) := by
  refine ⟨by simp [h.unit],fun L hl hp => ?_⟩
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg ha (h.positive _ hl hp)

theorem sum {u : I → Word → ℝ} (h : ∀ i : I, Angular ν (u i)) : Angular ν (∑ i, u i) := by
  refine ⟨by simp [Finset.sum_apply,fun i => (h i).unit],fun L hl hp => ?_⟩
  rw [map_sum]
  exact Finset.sum_nonneg fun i _ => (h i).positive _ hl hp

theorem tested (h : Angular ν v) (hν : Length.Return.Active ν)
    (Q : Word) (p : I → Word) (a : I → ℝ) (t : ℝ) :
    0 ≤ v Q + 2*t * Compute.first (corr ν) Q p a v +
      t^2 * Compute.second (corr ν) Q p a v := by
  have hh := h.positive (Compute.form (corr ν) Q p a t)
    (Compute.form_vacuum _ _ _ _ _) fun P => by
      rw [show pair ν P = Compute.pair (corr ν) P from rfl,Compute.form_eval]
      exact polynomial hν P Q p a t
  simpa only [Compute.form,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,Compute.base _ _ _ (NonGaussian.Dipole.corr_one ν) h.unit] using hh

theorem nonneg (h : Angular ν v) (hν : Length.Return.Active ν) (Q : Word) : 0 ≤ v Q := by
  simpa only [mul_zero,zero_mul,zero_pow two_ne_zero,add_zero] using
    h.tested hν Q (fun _ : Unit => 1) (fun _ => 0) 0

theorem mixture (h : Angular ν v) (hν : Length.Return.Active ν)
    {J : Type} [Fintype J] (Q : J → Word) (p : I → Word) (a : I → ℝ)
    {b : J → ℝ} (hb : ∀ j, 0 ≤ b j) (t : ℝ) :
    0 ≤ (∑ j, b j * v (Q j)) +
      2*t * (∑ j, b j * Compute.first (corr ν) (Q j) p a v) +
      t^2 * (∑ j, b j * Compute.second (corr ν) (Q j) p a v) := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun j _ => ?_
  exact (mul_nonneg (hb j) (h.tested hν (Q j) p a t)).trans_eq (by ring)

end Angular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica
end
