module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Pair
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Weak recovery by spatial smoothing of the spectral test vector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open MeasureTheory Filter Margin ClosedSubmodule
open Critical.Rotation (EnergyPoint)
open Turn (Event)
open scoped InnerProductSpace ComplexConjugate Topology

variable {σ : Measure EnergyPoint} [SigmaFinite σ] {f : Event → ℝ}
    {X : ℕ → Lp ℂ 2 σ} {u : Lp ℂ 2 σ}

theorem weak (hf : Integrable f) (hu : ⇑u =ᵐ[σ] Reading.read f)
    (hX : ∀ n, ⇑(X n) =ᵐ[σ] spatialFactor n) (y : Lp ℂ 2 σ) :
    Tendsto (fun n => ∫ p, (f p : ℂ) * ⟪y,shift p (X n)⟫_ℂ) atTop (𝓝 ⟪y,u⟫_ℂ) := by
  let g := fun z => ⟪y z,u z⟫_ℂ
  have hg : Integrable g σ := L2.integrable_inner (𝕜 := ℂ) y u
  rw [L2.inner_def]
  have ht : Tendsto (fun n => ∫ z, spatialFactor n z * g z ∂σ) atTop (𝓝 (∫ z, g z ∂σ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖g z‖)
      (fun n => (measurable_spatialFactor n).aestronglyMeasurable.mul hg.1) hg.norm
      (fun n => .of_forall fun z => ?_) (.of_forall fun z => ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_spatialFactor_le n z)
    · simpa only [one_mul] using (spatialFactor_tendsto z).mul_const (g z)
  refine ht.congr fun n => ?_
  rw [← pair hf]
  refine integral_congr_ae ?_
  filter_upwards [hX n,hu] with z hz hv
  simp only [g,hz,hv,RCLike.inner_apply]
  ac_rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem local_of_translates (V : Lp ℂ 2 σ →ₗᵢ[ℂ] E) {L : ClosedSubmodule ℝ E}
    (hf : Integrable f) (hu : ⇑u =ᵐ[σ] Reading.read f)
    (hX : ∀ n, ⇑(X n) =ᵐ[σ] spatialFactor n)
    (hl : ∀ᶠ n in atTop, ∀ p ∈ tsupport f, V (shift p (X n)) ∈ L) : V u ∈ L := by
  rw [← ClosedSubmodule.orthogonal_orthogonal_eq L]
  refine (ClosedSubmodule.mem_orthogonal _ _).mpr fun y hy => ?_
  let Y := V.toContinuousLinearMap.adjoint y
  have he (x : Lp ℂ 2 σ) : ⟪Y,x⟫_ℂ = ⟪y,V x⟫_ℂ :=
    V.toContinuousLinearMap.adjoint_inner_left x y
  rw [inner_real_eq_re_inner,← he]
  refine tendsto_nhds_unique ((Complex.continuous_re.tendsto _).comp (weak hf hu hX Y))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [hl] with n hn
  let F := fun p : Event => (f p : ℂ) * ⟪Y,shift p (X n)⟫_ℂ
  change 0 = (∫ p, F p).re
  by_cases hi : Integrable F
  · symm
    refine (integral_re hi).symm.trans ?_
    change (∫ p, (F p).re) = 0
    apply integral_eq_zero_of_ae
    refine .of_forall fun p => ?_
    by_cases hp : p ∈ tsupport f
    · have hz := (ClosedSubmodule.mem_orthogonal' _ _).mp hy _ (hn p hp)
      rw [inner_real_eq_re_inner] at hz
      simp [F,he,Complex.mul_re,hz]
    simp [F,image_eq_zero_of_notMem_tsupport hp]
  · rw [integral_undef hi,Complex.zero_re]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
