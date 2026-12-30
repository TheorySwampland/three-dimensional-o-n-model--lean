module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Quadrature.Cell

/-! Control the discrepancy and absolute size of each rounded thermal work density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Diagonal

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology
open QFTInfra.Foundation
open Stress (position)
open Design (fraction fraction_pos fraction_le fraction_bound)

variable {S : LatticeFamily} {Q : FieldLaw 2} {m : ℕ} {d : Design}
    {η c C r D : ℝ} {l : Fin m → Fin 2} {q : Sequence S Q}
open Collision (cell rounded)
open Selection.Network.Eliminate.Origin.Cap.Traction (Steady Room)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential pairing velocity)

variable (u : Diagonal q d l r D) {f : Fin m → RealTest} {v : Config 2 m} {P : Potential}

def continuum (hf : ∀ i, HasCompactSupport ⇑(f i)) (P : Potential)
    (k : ℕ) (a : Site) (y : Config 2 m) :=
  Motion.density (d.limitTensor S Q) l (Selection.Network.Eliminate.Origin.Cap.Traction.current P)
    (rounded (u.spacing k) ∘ y) (position (u.spacing k) a) * u.tests hf k y

theorem discrepancy (hf : ∀ i, HasCompactSupport ⇑(f i)) (hr : Room f v P r D) :
    ∃ C : ℝ, ∀ᶠ k in atTop, ∀ a y,
      |u.integrand hf P k a y - u.continuum hf P k a y| ≤ C * tolerance k := by
  obtain ⟨B,hB,ht⟩ := u.size hf
  obtain ⟨A,hA,hg⟩ := gradient_bound P D
  refine ⟨9*A*B,?_⟩
  filter_upwards [ht,u.separated hf hr] with k hk hs a y
  let x := position (u.spacing k) a
  have hε : 0 < tolerance k := by unfold tolerance; positivity
  rw [integrand,continuum,← sub_mul,abs_mul]
  by_cases hy : u.tests hf k y = 0
  · rw [hy,abs_zero,mul_zero]
    positivity
  rw [matrix_eq,limit_density,← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib,← mul_sub]
  by_cases hx : Active P x
  · have hu : position (u.spacing k) ∘ u.sites k a y ∈ domain m r D := by
      rw [u.sites_eq]
      exact hs y hy x hx
    have hle (p t) := u.accurate k p t (u.sites k a y) hu
    change ∀ p t, |entry (q.b (u.i k)) (q.z (u.i k)) (q.table d (u.j k) (u.i k) p t) l
      (u.sites k a y) - d.limitTensor S Q m l (position (u.spacing k) ∘ u.sites k a y) p t 0| ≤ _ at hle
    simp_rw [u.sites_eq] at hle
    refine (mul_le_mul (contract_bound hA (hg x (active_bound hr hx)) hle)
      (hk y) (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have h0 (p t : Fin 3) : gradient P (position (u.spacing k) a) p t = 0 :=
    Classical.byContradiction fun h => hx ⟨p,t,h⟩
  simp only [h0,zero_mul,Finset.sum_const_zero,abs_zero]
  positivity

theorem bounded (hF : Motion.Regular (d.limitTensor S Q))
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hr : Room f v P r D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ a y, |u.integrand hf P k a y| ≤ C := by
  obtain ⟨B,hB,ht⟩ := u.size hf
  obtain ⟨A,hA,hg⟩ := gradient_bound P D
  have hρ := hr.radius
  obtain ⟨E,hE,he⟩ := origin_bound hF l (compact_domain m r D)
    (show 0 < 2 * min 1 (r/16) by positivity) (fun _ hy => hy.2)
  obtain ⟨C,hc⟩ := u.discrepancy hf hr
  have hlim : Tendsto (fun k => C * tolerance k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (show Tendsto tolerance atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).const_mul C
  refine ⟨1 + 9*A*E*B,by positivity,?_⟩
  filter_upwards [ht,u.separated hf hr,hc,hlim.eventually_le_const one_pos] with k hk hs hc hle a y
  by_cases hx : Active P (position (u.spacing k) a)
  · by_cases hy : u.tests hf k y = 0
    · rw [integrand,hy,mul_zero,abs_zero]
      positivity
    refine (norm_le_norm_sub_add _ (u.continuum hf P k a y)).trans
      (add_le_add ((hc a y).trans hle) ?_)
    rw [Real.norm_eq_abs,continuum,abs_mul,limit_density]
    exact mul_le_mul (contract_bound hA (hg _ (active_bound hr hx)) (he _ (hs y hy _ hx)))
      (hk y) (abs_nonneg _) (by positivity)
  rw [u.vanishes hx hf,Pi.zero_apply,abs_zero]
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Diagonal
end
