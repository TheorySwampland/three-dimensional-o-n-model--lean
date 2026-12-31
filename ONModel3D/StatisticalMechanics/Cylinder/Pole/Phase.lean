module

public import ONModel3D.StatisticalMechanics.Cylinder.Pole.Symbol
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Semicontinuity
public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Mirror
public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Unit
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Axis

/-! The ordered state approached by a positive field measures both coefficients in
the response law. Its transverse coordinate is the centered observable in the
reflection-positive comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole

open Filter MeasureTheory Stiffness Stiffness.Continuity
open Stiffness.Deficit (fieldPhase)
open Stiffness.Slab (fieldKernel)
open ExternalField (unit zeroState)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {i j : Fin N} {β h ρ A : ℝ}

theorem field_phase_limit (hN : 2 ≤ N.val) (hβ : 0 < β) (i : Fin N) :
    Tendsto (fieldPhase β i) (𝓝[>] 0) (𝓝 (zeroState β (unit i))) := by
  rw [← ExternalField.selectedState_zero]
  refine ((ExternalField.selectsPhases hN).removal β hβ (unit i)).tendsto.comp
    (f := fun t : ℝ => (β, unit i, t)) ?_
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds),?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (show 0 < t from ht).le

theorem magnetization_limit (hN : 2 ≤ N.val) (hβ : 0 < β) (i : Fin N) :
    Tendsto (fun h => magnetization (fieldPhase β i h) i) (𝓝[>] 0)
      (𝓝 (spontaneousMagnetization N β)) := by
  have hl := ((EuclideanSpace.proj i).continuous.tendsto _).comp
    (((PhaseDiagram.continuous_magnetization N).tendsto _).comp (field_phase_limit hN hβ i))
  change Tendsto (fun h => magnetization (fieldPhase β i h) i) _ (𝓝 (magnetization (zeroState β (unit i)) i)) at hl
  rw [(ExternalField.zeroState_spec hβ _).2.2] at hl
  simpa only [PiLp.smul_apply,smul_eq_mul,unit,PiLp.single_apply,ite_true,mul_one] using hl

theorem zero_reflected (hβ : 0 < β) (i : Fin N) :
    IsReflectionPositiveState (zeroState β (unit i)).toMeasure :=
  (isPhaseFamily_zeroState (unit i)).reflectionPositive hβ

theorem zero_coefficients (hij : i ≠ j) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (law : ResponseLaw N β ρ A) :
    HasResponse β (zeroState β (unit i)) (basicRotation i j) (basicRotation i j) ρ ∧
    ∃ F : Momentum → ℂ, HasSymbol
        (spinKernel (zeroState β (unit i)) (unit j).val (unit j).val) 0 F ∧
      Tendsto (fun k => momentumSq k * F k) (𝓝[≠] 0) (𝓝 (A : ℂ)) := by
  obtain ⟨ν,hν,hmag⟩ := law.realized (unit i)
  have he := (ExternalField.zeroState_iff hβ (unit i) ν).mp ⟨hν.2.1,hν.1,hmag⟩
  rw [← he]
  obtain ⟨e,he',hresp,hspin⟩ := law.phase ν hν
  have heq : e = unit i := Subtype.ext (smul_right_injective _ hm.ne' (he'.symm.trans hmag))
  subst e
  have hu : ⟪(unit j).val,(unit i).val⟫_ℝ = 0 := by
    rw [unit,unit,EuclideanSpace.inner_single_left]
    simp [hij.symm]
  constructor
  · have ht : basicRotation i j (unit i).val = (unit j).val := by
      change planeRotation (unit i) (unit j) (unit i).val = _
      simp only [planeRotation,sub_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
        real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,one_smul,hu,zero_smul,sub_zero]
    simpa only [ht,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,mul_one] using
      hresp _ _ (basicRotation_skew i j) (basicRotation_skew i j)
  · obtain ⟨F,hF,hp⟩ := hspin hm (unit j).val (unit j).val
    refine ⟨F,hF,?_⟩
    simpa only [hu,zero_mul,sub_zero,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,
      one_pow,mul_one] using hp

theorem transverse_kernel (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h) :
    spinKernel (fieldPhase β i h) (unit j).val (unit j).val = fieldKernel β i j h := by
  funext x
  have hs := (ExternalField.selectedState_spec hN hβ (unit i) hh).stationary
  rw [spinKernel_eq _ hs]
  have hu (v : SpinSpace N) : ⟪(unit j).val,v⟫_ℝ = v j := by
    rw [unit,EuclideanSpace.inner_single_left]
    simp
  simp only [hu,Susceptibility.Kernel.transverse_zero hN hij hβ hh,
    zero_pow two_ne_zero,sub_zero,fieldKernel]

theorem transverse_symbol (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h) :
    HasSymbol (spinKernel (fieldPhase β i h) (unit j).val (unit j).val) 0
      (transform (fieldKernel β i j h)) := by
  rw [transverse_kernel hN hij hβ hh]
  exact symbol (Susceptibility.Kernel.summable hN hij hβ hh)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole
end
