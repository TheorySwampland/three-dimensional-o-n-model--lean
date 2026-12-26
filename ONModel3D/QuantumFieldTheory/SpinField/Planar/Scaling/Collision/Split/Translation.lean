module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Translation.Expansion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit
import Mathlib.Tactic.FieldSimp

/-! Pass the common translation of the positive legs to the field law.
For each allowed displacement refine its lattice without changing the
physical shift. The only extra factors are Riemann sums of two densities. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

open Critical Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint IsUnitBumpAt shiftProbe)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

namespace Translation

private theorem weighted {I J : Type} [Fintype I] [Fintype J] {b : I → ℝ} {c : J → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j) (p q : I → J → ℝ) {M : ℝ}
    (h : ∀ i j, |p i j - q i j| ≤ M) :
    |(∑ i, ∑ j, b i * c j * p i j) - (∑ i, ∑ j, b i * c j * q i j)| ≤
      (∑ i, b i) * (∑ j, c j) * M := by
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hn := mul_nonneg (hb i) (hc j)
  rw [← mul_sub, abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (h i j) hn

theorem lattice_bound (hS : IsRawField S) (a : Spacing) (w : Site) (k : ℕ)
    {x y : Point 2} {δ M : ℝ} {f g : RealTest}
    (hf : IsUnitBumpAt f x δ) (hg : IsUnitBumpAt g y δ)
    (h : ∀ (u v : Fin k → Site), (∀ i, dist (latticePoint a.val (u i)) x ≤ δ) →
      (∀ i, dist (latticePoint a.val (v i)) y ≤ δ) →
      |sites ν (z a).val (fun i => w + u i) v - sites ν (z a).val u v| ≤ M) :
    |repeated (law ν S z a) k (shiftProbe (latticePoint a.val w) f) g -
      repeated (law ν S z a) k f g| ≤ gridMass a f ^ k * gridMass a g ^ k * M := by
  obtain ⟨s, hs, hu⟩ := sample_exists a hf
  obtain ⟨t, ht, hv⟩ := sample_exists a hg
  rw [shifted ν hS z hs ht, unshifted ν hS z hs ht, ← weight_sum hs, ← weight_sum ht]
  refine weighted (weight_nonneg a hf) (weight_nonneg a hg) _ _ ?_
  intro u v
  exact h (fun i => (u i).val) (fun i => (v i).val)
    (fun i => hu (u i)) (fun i => hv (v i))

/-- All subdivisions contain the original displacement exactly. -/
theorem refine_grid {u : Point 2} (hu : OnGrid u) :
    ∃ a : ℕ → Spacing, Tendsto a atTop atBot ∧ ∀ j, ∃ w : Site, latticePoint (a j).val w = u := by
  obtain ⟨b, w, rfl⟩ := hu
  let a (j : ℕ) : Spacing := ⟨b.val / ((j + 1 : ℕ) : ℝ), div_pos b.property (by positivity)⟩
  refine ⟨a, NonGaussian.Ratio.tendsto_atBot_of_vanishing ?_, ?_⟩
  · exact (tendsto_const_nhds (x := b.val)).div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  intro j
  refine ⟨(j + 1) • w, ?_⟩
  funext i
  change b.val / ((j + 1 : ℕ) : ℝ) * (((j + 1) • w) i : ℝ) = b.val * (w i : ℝ)
  rw [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  field_simp

end Translation

theorem translation (h : Input ν S z μ Δ) (ht : Travel ν z) : Translation μ := by
  intro k x y hxy
  obtain ⟨δ, C, hδ, hC, ht⟩ := ht k x y hxy
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro f g hf hg u hu hsmall
  obtain ⟨a, ha, hw⟩ := Translation.refine_grid hu
  have hr (F : RealTest) :
      Tendsto (fun j => repeated (law ν S z (a j)) k F g) atTop (𝓝 (repeated μ k F g)) :=
    ((Complex.continuous_re.tendsto _).comp
      (tendsto_moment h.limit (List.replicate k F) (List.replicate k g))).comp ha
  have hm : Tendsto (fun j => gridMass (a j) f ^ k * gridMass (a j) g ^ k * (C * ‖u‖))
      atTop (𝓝 (C * ‖u‖)) := by
    have hp := ((Collision.tendsto_gridMass f).comp ha).pow k
    have hq := ((Collision.tendsto_gridMass g).comp ha).pow k
    simpa only [Function.comp_apply, hf.mass, hg.mass, one_pow, one_mul] using
      (hp.mul hq).mul_const (C * ‖u‖)
  refine le_of_tendsto_of_tendsto ((hr (shiftProbe u f)).sub (hr f)).abs hm ?_
  filter_upwards [ha.eventually ht] with j hj
  obtain ⟨w, hw⟩ := hw j
  rw [← hw] at hsmall ⊢
  exact Translation.lattice_bound h.raw (a j) w k hf hg
    (fun v t hv ht => hj v t hv ht w hsmall)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split
