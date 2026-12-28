module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Rescale
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! The mass law and the energy law in the same normalization.
Convolving the former with Lebesgue measure on the positive half-line
gives exactly the latter. This realization of the cumulative density
avoids choosing versions of a Radon–Nikodym derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Collision Filter MeasureTheory NonGaussian Set
open Harmonic.Spectrum (Yukawa)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
    {η r : ℝ} {m : Measure ℝ}

theorem line_decay (h : Thermal.Reheat.Strict (line μ) η) :
    Tendsto (line μ) atTop (𝓝 0) := by
  obtain ⟨c, _, hc, _, hh⟩ := h.growth
  have hu := ((tendsto_rpow_atTop (add_pos one_pos h.gap)).const_mul_atTop hc).const_div_atTop
    (line μ 1)
  refine squeeze_zero' ((eventually_gt_atTop 0).mono fun r hr => (h.positive r hr).le) ?_ hu
  filter_upwards [eventually_ge_atTop 1] with r hr
  have h₁ := (hh _ _ one_pos hr).1
  rw [div_one, mul_comm (c * _)] at h₁
  exact (le_div_iff₀ (mul_pos hc (Real.rpow_pos_of_pos (one_pos.trans_le hr) _))).mpr h₁

theorem mass_law (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hg : Growth ν η) :
    ∃ m : Measure ℝ, Yukawa (spatial μ) m := by
  obtain ⟨σ, hσ⟩ := joint_energy hν hS hp hμ
  exact ⟨_, hσ.mixture (spatial_radial hν hS hp hμ) (line_decay (hg.strict hν hS hp hμ))⟩

def shell (m : Measure ℝ) :=
  (m.prod (volume.restrict (Ioi (0 : ℝ)))).map fun q => q.1 + q.2

theorem shell_energy (hm : ∀ᵐ x ∂m, 0 ≤ x) : ∀ᵐ x ∂shell m, 0 < x := by
  rw [shell, ae_map_iff (by fun_prop) measurableSet_Ioi]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const
    (measurable_fst.add measurable_snd))).mpr
  filter_upwards [hm] with x hx
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact add_pos_of_nonneg_of_pos hx hy

private theorem shell_split (r : ℝ) (z : ℝ × ℝ) :
    Real.exp (-(r * (z.1 + z.2))) = Real.exp (-(r * z.1)) * Real.exp (-r * z.2) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem shell_damp (hr : 0 < r) (hi : Integrable (fun x => Real.exp (-(r * x))) m) :
    Integrable (fun x => Real.exp (-(r * x))) (shell m) := by
  rw [shell, integrable_map_measure (g := fun x => Real.exp (-(r * x))) (by fun_prop)
    (by fun_prop)]
  exact (hi.mul_prod (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0)).congr
    (Eventually.of_forall fun z => (shell_split r z).symm)

theorem laplace_shell [SFinite m] (hr : 0 < r) : laplace (shell m) r = laplace m r / r := by
  rw [laplace, shell, integral_map (f := fun x => Real.exp (-(r * x))) (by fun_prop)
    (by fun_prop)]
  simp only [shell_split]
  rw [integral_prod_mul (fun x => Real.exp (-(r * x))) (fun y => Real.exp (-r * y)),
    integral_exp_mul_Ioi (neg_neg_of_pos hr)]
  simp [laplace, div_eq_mul_inv]

theorem energy_from_mass (hm : Yukawa (spatial μ) m) : AxialMeasure (shell m) μ := by
  refine ⟨(shell_energy hm.nonneg).mono fun _ hx => hx.le,
    fun r hr => shell_damp hr (hm.integrable r hr), fun r hr => ?_⟩
  have := hm.locallyFinite
  rw [laplace_shell hr]
  exact (hm.axis r hr).symm

theorem axialSpectrum_eq_shell (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hm : Yukawa (spatial μ) m) :
    axialSpectrum μ = shell m :=
  (physical hν hS hp hμ).unique (energy_from_mass hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
