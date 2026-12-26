module

public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Torus
public import ONModel3D.StatisticalMechanics.Susceptibility.Common
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Action

/-! Local convergence in the homogeneous field on arbitrary growing quotients.
At zero field the periodic kernel has the isotropic normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel

open Filter MeasureTheory PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open Stiffness.Slab (fieldKernel torusKernel)
open ExternalField (selectedState selectedState_spec)
open QuantumFieldTheory.SpinField.Critical (spinSymmetric_of_isotropic)
open QuantumFieldTheory.SpinField.Critical.Activation (fieldState fieldLaw integral_fieldLaw)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h : ℝ}

theorem tendsto_state (hN : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h)
    {ι : Type*} {l : Filter ι} {A : ι → Type} [∀ k, AddCommGroup (A k)] [∀ k, Fintype (A k)]
    {p : ∀ k, Site →+ A k} (hp : ∀ S : Finset Site, ∀ᶠ k in l, Set.InjOn (p k) (S : Set Site)) :
    Tendsto (fun k => fieldState β (p k) i h) l
      (𝓝 (selectedState N β (ExternalField.unit i) h)) := by
  refine tendsto_nhds_of_unique_mapClusterPt fun μ hμ => ?_
  obtain ⟨U, hU, ht⟩ := mapClusterPt_iff_ultrafilter.mp hμ
  obtain ⟨ht', hg⟩ := ExternalField.fieldGibbs_of_periodic_tendsto
    (p := p) (fun S => (hp S).filter_mono hU) ht
  exact (selectedState_spec hN hβ (ExternalField.unit i) hh).unique μ ht' hg

theorem tendsto_cube (hN : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) :
    Tendsto (fun L : Side => fieldState β (project L) i h) atTop
      (𝓝 (selectedState N β (ExternalField.unit i) h)) :=
  tendsto_state hN hβ hh (p := project) eventually_injOn

theorem continuous_pair (j : Fin N) (x : Site) :
    Continuous fun μ : ProbabilityMeasure (SpinConfiguration N) =>
      ∫ σ, (σ 0).val j * (σ x).val j ∂μ.toMeasure :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_, (FixedCenter.Large.Response.continuous_spin_coord (0 : Site) j).mul
      (FixedCenter.Large.Response.continuous_spin_coord x j)⟩ : C(SpinConfiguration N, ℝ))

theorem periodic_pair {A : Type} [AddCommGroup A] [Fintype A] (p : Site →+ A) (x : Site) :
    (∫ σ, (σ 0).val j * (σ x).val j ∂(fieldState β p i h).toMeasure) =
      torusKernel i j β h p (p x) := by
  have hc (y : Site) := FixedCenter.Large.Response.continuous_spin_coord y j
  rw [fieldState, integral_periodLaw _ _ (show Continuous fun σ : SpinConfiguration N =>
    (σ 0).val j * (σ x).val j from (hc 0).mul (hc x)),
    torusKernel, Stiffness.Slab.kernel_eq_fieldLaw]
  simp only [extendPeriod, map_zero]

theorem tendsto_torus (hN : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) (x : Site) :
    Tendsto (fun L : Side => torusKernel i j β h (project L) (project L x)) atTop
      (𝓝 (fieldKernel β i j h x)) :=
  (((continuous_pair j x).tendsto _).comp (tendsto_cube (i := i) hN hβ hh)).congr
    fun L => periodic_pair (project L) x

theorem periodic_zero {A : Type} [AddCommGroup A] [Fintype A] (p : Site →+ A) (x : Site) :
    torusKernel i j β 0 p (p x) = spinTwoPoint (torusState N β p) x / N := by
  have hs := spinSymmetric_of_isotropic (rotate_torusState (N := N) β p)
  have hc (y : Site) := FixedCenter.Large.Response.continuous_spin_coord y j
  have ht := hs.coordinate_pair (stationary_torusState N β p) j 0 x
  rw [sub_zero, torusState, integral_periodLaw _ _ (show Continuous fun σ : SpinConfiguration N =>
    (σ 0).val j * (σ x).val j from (hc 0).mul (hc x))] at ht
  rw [torusKernel, Stiffness.Slab.kernel_eq_fieldLaw, integral_fieldLaw]
  simpa [torusState, extendPeriod, QuantumFieldTheory.SpinField.Critical.Activation.fieldFactor] using ht

theorem tendsto_zero (hN : 2 ≤ N.val) (hβ : 0 < β) (x : Site) :
    Tendsto (fun L : Side => torusKernel i j β 0 (project L) (project L x)) atTop
      (𝓝 (spinTwoPoint (isotropicState N β) x / N)) := by
  have ht := Threshold.periodic_limit hN hβ (a := id) tendsto_const_nhds tendsto_side
  refine ((((continuous_spinTwoPoint N x).tendsto _).comp ht).div_const (N : ℝ)).congr ?_
  exact fun L => (periodic_zero (project L) x).symm

theorem nonneg (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h) (x : Site) :
    0 ≤ fieldKernel β i j h x :=
  (Stiffness.Slab.fieldKernel_moment hN hij hβ hh).1 x

theorem le_one (hN : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) (x : Site) :
    fieldKernel β i j h x ≤ 1 :=
  le_of_tendsto' (tendsto_torus hN hβ hh x) fun L => torus_le_one i j β h (project L x)

/-- Pointwise transverse domination in the range with the two-block comparison. -/
theorem le_zero (hN : 2 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hβ : 0 < β)
    (hh : 0 < h) (x : Site) :
    fieldKernel β i j h x ≤ spinTwoPoint (isotropicState N β) x / N := by
  refine le_of_tendsto_of_tendsto' (tendsto_torus hN hβ hh x)
    (tendsto_zero (i := i) (j := j) hN hβ x) fun L => ?_
  exact Stiffness.Slab.kernel_anti (u := Prod.fst) (v := FixedCenter.Large.target (project L))
    hN h4 hij (fun _ => hβ.le) (fun _ => le_rfl) (fun _ => hh.le) _ _

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel
end
