module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts
import Mathlib.Tactic.Ring

/-! A cutoff equal to one at one mark and zero near all the others.
Changing this cutoff does not change the conformal charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (Tensor magneticExtension)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
open Planar.Stress.WardFlux (jac)
open Planar.Stress.WardFlux.Single (Killing)
open Planar.Stress.Visible.Spin (Family)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff RealInnerProductSpace

open Planar.Stress.Fixed (Observable)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable} {U : Ultrafilter ℕ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

variable {χ ψ : Point 2 → ℝ} {x : Point 2} {z : Config 2 n} {V : Point 2 → Point 2}

/-- Only the marked point lies in the support of the cutoff. -/
structure Screen (R₀ : ℝ) (x : Point 2) (z : Config 2 n) (χ : Point 2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  safe : ∀ y ∈ tsupport χ, Free₀ R₀ (Fin.cons y z)
  one : χ =ᶠ[𝓝 x] fun _ => 1

theorem Screen.free (h : Screen R₀ x z χ) : Free₀ R₀ (Fin.cons x z) :=
  h.safe _ (subset_tsupport _ (by change χ x ≠ 0; rw [h.one.self_of_nhds]; exact one_ne_zero))

theorem Screen.extra (h : Screen R₀ x z χ) {y : Point 2}
    (hz : Free₀ R₀ (Fin.cons y z)) (hn : x ≠ y) : Free₀ R₀ (Fin.cons y (Fin.cons x z)) := by
  refine ⟨Fin.cons_injective_iff.mpr ⟨?_,h.free.1⟩,?_⟩
  · rintro ⟨i,hi⟩
    cases i using Fin.cases with
    | zero => exact hn hi
    | succ i => exact (Fin.cons_injective_iff.mp hz.1).1 ⟨i,hi⟩
  intro i
  cases i using Fin.cases with
  | zero => exact hz.2 0
  | succ i => exact h.free.2 i

theorem Screen.slope (h : Screen R₀ x z χ) {y : Point 2} (hy : y ∈ tsupport (fderiv ℝ χ)) :
    Free₀ R₀ (Fin.cons y (Fin.cons x z)) := by
  refine h.extra (h.safe y (tsupport_fderiv_subset ℝ hy)) ?_
  rintro rfl
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hy
  filter_upwards [h.one.eventually_nhds] with p hp
  rw [Filter.EventuallyEq.fderiv_eq hp,fderiv_const_apply,Pi.zero_apply]

theorem Screen.difference (h : Screen R₀ x z χ) (k : Screen R₀ x z ψ) {y : Point 2}
    (hy : y ∈ tsupport (χ - ψ)) : Free₀ R₀ (Fin.cons y (Fin.cons x z)) := by
  refine h.extra ?_ ?_
  · by_cases hu : y ∈ tsupport χ
    · exact h.safe y hu
    refine k.safe y (by
      by_contra hv
      refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hy
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hu,notMem_tsupport_iff_eventuallyEq.mp hv] with p hp hp'
      simp only [Pi.sub_apply,hp,hp',Pi.zero_apply,sub_zero])
  · rintro rfl
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hy
    filter_upwards [h.one,k.one] with p hp hp'
    simp only [Pi.sub_apply,hp,hp',Pi.zero_apply,sub_self]

theorem density_continuous {H : Point 2 → Tensor} (hχ : ContDiff ℝ ∞ χ) (hV : Continuous V)
    (hH : ∀ y ∈ tsupport (fderiv ℝ χ), ContinuousAt H y) : Continuous (density H V χ) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  by_cases hy : y ∈ tsupport (fderiv ℝ χ)
  · refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact ((((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt.mul
      ((continuous_apply j).comp hV).continuousAt).mul (continuousAt_pi.mp (continuousAt_pi.mp (hH y hy) i) j))
  · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with y' h
    simp [density,h]

theorem density_support (H : Point 2 → Tensor) (V : Point 2 → Point 2) (χ : Point 2 → ℝ) :
    tsupport (density H V χ) ⊆ tsupport (fderiv ℝ χ) := by
  refine closure_minimal (fun y hy => subset_tsupport _ ?_) (isClosed_tsupport _)
  change fderiv ℝ χ y ≠ 0
  exact fun he => hy (by simp [density,he])

theorem Screen.integrable (h : Screen R₀ x z χ) (S : Scene hν s T W κ M δ m X U K Λ)
    (η : Fin n → Mark) (μ : Mark) (hV : Continuous V) :
    Integrable (density (tensorAt Λ Δ W (Fin.cons μ η) (Fin.cons x z)) V χ) := by
  refine (density_continuous h.smooth hV fun y hy => S.tensor_continuousAt _ (h.slope hy)).integrable_of_hasCompactSupport ?_
  exact (h.compact.fderiv ℝ).isCompact.of_isClosed_subset (isClosed_tsupport _) (density_support _ _ _)

theorem charge_zero (S : Scene hν s T W κ M δ m X U K Λ) (η : Fin n → Mark)
    (hV : ContDiff ℝ ∞ V) (hk : Killing V) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hf : ∀ y ∈ tsupport χ, Free₀ R₀ (Fin.cons y z)) : charge (tensorAt Λ Δ W η z) V χ = 0 := by
  have h := power_zero S η (hχ.smul hV) hc.smul_right (fun y hy => hf y (tsupport_smul_subset_left χ V hy))
  refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_)) h
  change density _ _ _ y = power (tensorAt Λ Δ W η z) (fun u => χ u • V u) y
  by_cases hy : y ∈ tsupport χ
  · exact (power_cut S η hV hk hχ (hf y hy)).symm
  · rw [power_product _ hV hχ,image_eq_zero_of_notMem_tsupport hy,zero_mul,add_zero]

theorem Screen.compare (h : Screen R₀ x z χ) (k : Screen R₀ x z ψ) (S : Scene hν s T W κ M δ m X U K Λ)
    (η : Fin n → Mark) (μ : Mark) (hV : ContDiff ℝ ∞ V) (hk : Killing V) :
    charge (tensorAt Λ Δ W (Fin.cons μ η) (Fin.cons x z)) V χ =
      charge (tensorAt Λ Δ W (Fin.cons μ η) (Fin.cons x z)) V ψ := by
  apply sub_eq_zero.mp
  unfold charge
  rw [← integral_sub (h.integrable S η μ hV.continuous) (k.integrable S η μ hV.continuous)]
  refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_))
    (charge_zero S (Fin.cons μ η) hV hk (h.smooth.sub k.smooth) (h.compact.sub k.compact) (fun _ hy => h.difference k hy))
  simp only [density,fderiv_fun_sub (h.smooth.differentiable (by simp) y) (k.smooth.differentiable (by simp) y),
    sub_apply,sub_mul,Finset.sum_sub_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
end
