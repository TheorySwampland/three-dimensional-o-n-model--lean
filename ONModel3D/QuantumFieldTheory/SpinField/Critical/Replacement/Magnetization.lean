module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Free
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! From the weighted height to the unweighted positive-boundary
magnetization. A hyperplane section has zero spherical measure, and
a finite Gibbs marginal is absolutely continuous with respect to its
reference law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Sign
open scoped Topology InnerProductSpace NNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ Ω S : Finset Site} {u : Spin N} {σ τ : SpinConfiguration N}

open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped Pointwise

theorem sphere_height_ne (u : Spin N) : ∀ᵐ s ∂sphereLaw N, height u s ≠ 0 := by
  let H := LinearMap.ker (innerSL ℝ u.val).toLinearMap
  have hh : H ≠ ⊤ := by
    intro he
    have hu : u.val ∈ H := he.symm ▸ Submodule.mem_top
    change ⟪u.val,u.val⟫_ℝ = 0 at hu
    rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow] at hu
    exact one_ne_zero hu
  let A := {s : Spin N | height u s = 0}
  have hm : MeasurableSet A := (isClosed_eq (continuous_height u) continuous_const).measurableSet
  have hs : Set.Ioo (0:ℝ) 1 • (Subtype.val '' A) ⊆ (H : Set (SpinSpace N)) := by
    intro x hx
    obtain ⟨r,_,_,⟨s,hs,rfl⟩,rfl⟩ := Set.mem_smul.mp hx
    exact H.smul_mem r (show s.val ∈ H from hs)
  have hz := measure_mono_null hs (Measure.addHaar_submodule volume H hh)
  apply ae_iff.mpr
  simp only [ne_eq,not_not]
  change sphereLaw N A = 0
  rw [sphereLaw,smul_apply,smul_eq_mul,Measure.toSphere_apply' _ hm,hz,mul_zero,mul_zero]

theorem gibbs_height_ne (hg : IsGibbsState β ν) (u : Spin N) (x : Site) :
    ∀ᵐ σ ∂ν.toMeasure, height u (σ x) ≠ 0 := by
  let S : Finset Site := {x}
  let i : ↥S := ⟨x,Finset.mem_singleton_self x⟩
  have hx := (measurePreserving_eval (fun _ : ↥S => sphereLaw N) i).quasiMeasurePreserving.ae
    (sphere_height_ne u)
  have he := (marginal_equivalent_reference (resamplesWindow_of_gibbs hg S)).1
  have hr : Measurable (S.restrict (π := fun _ => Spin N)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  exact ae_of_ae_map hr.aemeasurable (hx.filter_mono he.ae_le)

theorem height_flip (u s : Spin N) (b : Bool) :
    height u (Sign.flip u b s) = sign b * height u s := by
  cases b <;> simp [Sign.flip,sign,height_mirror]

theorem height_at (u : Spin N) (σ : SpinConfiguration N) (b : Assignment Λ) (x : Site) :
    height u (assign u (positive u σ) b x) = |height u (σ x)| * signAt b x := by
  by_cases hx : x ∈ Λ
  · rw [assign_in _ _ _ hx,height_flip,signAt,dite_eq_left hx]
    change _ * height u (upper u (upper u (σ x))) = _
    rw [height_abs,height_abs,abs_abs,mul_comm]
  · rw [assign_out _ _ _ hx,signAt,dite_eq_right hx,mul_one]
    exact height_abs _ _

theorem plus_height_single (u : Spin N) (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N)
    (x : Site) : plus u β Λ (observe (heightSum u {x})) σ = |height u (σ x)| * plusMag u β Λ σ x := by
  have he (τ : SpinConfiguration N) : observe (heightSum u {x}) τ = height u (τ x) := by
    change (∑ i : ↥({x} : Finset Site), height u (τ i.val)) = _
    rw [Finset.sum_coe_sort {x} (fun i => height u (τ i)),Finset.sum_singleton]
  simp only [plus,update,he,height_at,plusMag,Finset.mul_sum,mul_assoc]

theorem Controlled.ae_plusMag (hν : Controlled β ν) (hβ : 0 < β)
    (hm : spontaneousMagnetization N β = 0) (u : Spin N) (x : Site) :
    ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun Λ => plusMag u β Λ σ x) atTop (𝓝 0) := by
  obtain ⟨hν,μ,ht,hg,hd⟩ := hν
  filter_upwards [tendsto_height u hβ.le hm ht hg hd {x},gibbs_height_ne hν u x] with σ hσ hx
  have hl := hσ.div_const |height u (σ x)|
  simpa only [plus_height_single,zero_div,mul_div_cancel_left₀ _ (abs_ne_zero.mpr hx)] using hl

theorem Controlled.tendsto_plusMag (hν : Controlled β ν) (hβ : 0 < β)
    (hm : spontaneousMagnetization N β = 0) (u : Spin N) (x : Site) :
    Tendsto (fun Λ => ∫ σ, plusMag u β Λ σ x ∂ν.toMeasure) atTop (𝓝 0) := by
  have hl := tendsto_integral_filter_of_dominated_convergence (μ := ν.toMeasure)
    (F := fun Λ σ => plusMag u β Λ σ x) (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ))
    (Eventually.of_forall fun Λ => (continuous_plusMag u β Λ x).aestronglyMeasurable)
    (Eventually.of_forall fun Λ => Eventually.of_forall fun σ => by
      rw [Real.norm_eq_abs]; exact abs_plusMag _ _ _ _ _)
    (integrable_const _) (hν.ae_plusMag hβ hm u x)
  simpa only [integral_zero] using hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
