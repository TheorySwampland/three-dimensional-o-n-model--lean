module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Spin
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! The cell translation detector needs only the separated magnetic pair.
The unit magnetic covariance detects it before any stress or choice of
template coefficients has been constructed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open Critical.Interaction (Kernel)
open QFTInfra.Field.CorrelationFunction
open NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

namespace Response

open OrderedPhase.Wick (axisDerivative)
open ContactGrid

variable {Q : Microscopic} {u : Test}

/-- Translating one fixed real window reads the magnetic variation directly. -/
theorem tendsto_magneticReading (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ) (u : Test) :
    Tendsto (fun n => variation ν S z n u) atTop (𝓝 (magneticReading μ u)) := by
  have ht := (hl.2 2
    ![componentTest 0 (axisDerivative 0 u.left), componentTest 0 u.right]).2.2
  have hn := (ht.comp (Ratio.tendsto_atBot_of_vanishing mesh_vanishing)).const_mul (-u.speed)
  simp_rw [variation_eq ν hS]
  exact hn

namespace Cell.Buffer

variable (d : Buffer u)

theorem pair_bound (hm : HasSpinKernelLimit ν z K 2) (l : Fin 2 → Fin 2) :
    IsBoundedUnder (· ≤ ·) (meshFilter mesh d.pair)
      (norm ∘ fun q : ℕ × (Fin 2 → Site) => spinKernel ν z (mesh q.1) l q.2) := by
  obtain ⟨C, ρ, hC, hρ, hL⟩ := Transfer.exists_enclosed d.pair_compact d.pair_injective
  obtain ⟨D, _, hd⟩ := Transfer.magnetic_bound hm mesh_vanishing l hC hρ
  apply isBoundedUnder_of_eventually_le (a := D)
  apply eventually_meshFilter.mpr
  filter_upwards [hd] with n hn y hy
  simp only [Function.comp_apply, spinKernel, spinWord, Finset.prod_mul_distrib,
    integral_const_mul, Fin.prod_const, Real.norm_eq_abs]
  exact hn y (hL _ hy)

/-- Cell averaging of both magnetic windows changes the response by a
vanishing amount. Their separation is controlled by the magnetic law. -/
theorem tendsto_magnetic_delta (hS : IsRawField S) (hm : HasSpinKernelLimit ν z K 2) :
    Tendsto (fun n => variation ν S z n (d.family n) - variation ν S z n u)
      atTop (𝓝 0) := by
  have hd := (tendsto_grid_delta (F := d.derivativePair)
    (X := fun n => spinKernel ν z (mesh n) (fun _ => 0)) mesh_vanishing d.pair_compact
    d.continuous_derivativePair d.derivativePair_support
    (d.pair_bound hm (fun _ => 0))).const_mul (-u.speed)
  rw [mul_zero] at hd
  refine hd.congr fun n => ?_
  dsimp only [family]
  rw [mul_sub, ← d.variation_grid ν hS z n _, ← d.variation_grid ν hS z n _, d.sample_zero]

include d in
theorem tendsto_translation (hS : IsRawField S) (hl : HasFieldLimit atBot (law ν S z) μ)
    (hm : HasSpinKernelLimit ν z K 2) :
    Tendsto (fun n => translation ν z (mesh n) u) atTop (𝓝 (magneticReading μ u)) := by
  have he := (d.tendsto_magnetic_delta hS hm).add (tendsto_magneticReading hS hl u)
  rw [zero_add] at he
  apply he.congr'
  filter_upwards [d.eventual_scale] with n hn
  exact (sub_add_cancel _ _).trans (d.translation_eq ν hS z n hn).symm

theorem tendsto_latticeReading_magnetic (hw : WardLimit ν z Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ) (hm : HasSpinKernelLimit ν z K 2)
    (hc : ∀ᶠ n in atTop, CubicTensor (Q n) ∧ ∀ σ, (Q n σ).trace = 0)
    (hX : ∀ p, ∀ᶠ n in atTop, IntegrableProbe p (projection Q p n)) :
    Tendsto (fun n => latticeReading ν z (projection Q) n (d.family n)) atTop
      (𝓝 (magneticReading μ u)) := by
  have he := (hw u).add (d.tendsto_translation hS hl hm)
  rw [zero_add] at he
  apply he.congr'
  filter_upwards [hc, hX .diagonal, hX .shear, d.eventual_scale] with n hn hd hf hb
  have hJ (p : Part) : Integrable (projection Q p n) ν.toMeasure := by
    cases p
    · exact hd.integrable_state hν
    · exact hf.integrable_state hν
  rw [sub_add_cancel, d.response_eq ν hS z Q n hb, latticeReading_eq hν hS hn.1 hn.2 hJ]

end Cell.Buffer

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
