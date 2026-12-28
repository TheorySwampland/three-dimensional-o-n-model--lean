module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Phase
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Pass the phase correction through a physical integral and obtain analyticity of the full insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Phase

open Filter Finset
open scoped Topology

variable {G V U : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {M : G →L[ℝ] G}

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [CompleteSpace U] [CompleteSpace V]

theorem integral (L : V →L[ℝ] U) (Y : Ω → G →L[ℝ] V) (n : Ω → ℤ)
    (h : IsUnit (1+M))
    (hA : Integrable (fun i => L.comp (Y i)) μ)
    (hC : Integrable (fun i => paid (Y i) M (n i)) μ) :
    Integrable (fun i => L.comp (folded (Y i) M (n i))) μ ∧
    (∫ i, L.comp (folded (Y i) M (n i)) ∂μ) +
      (L.comp (∫ i, paid (Y i) M (n i) ∂μ)).comp M =
        ∫ i, L.comp (Y i) ∂μ := by
  let H := multiplier L M
  have he : (fun i => L.comp (folded (Y i) M (n i))) =
      (fun i => L.comp (Y i)) - (fun i => H (paid (Y i) M (n i))) :=
    funext fun i => eq_sub_of_add_eq (phase L (Y i) h (n i))
  rw [he]
  refine ⟨hA.sub (H.integrable_comp hC),?_⟩
  change (∫ i, L.comp (Y i) - H (paid (Y i) M (n i)) ∂μ) + H _ = _
  rw [integral_sub hA (H.integrable_comp hC),H.integral_comp_comm hC,sub_add_cancel]

variable [CompleteSpace G] {B : V → G →L[ℝ] G} {A : V → G →L[ℝ] U}
    {C : V → G →L[ℝ] V} {o : V}

/-- The fully displaced integral needs no independent analyticity estimate. -/
theorem analytic (L : V →L[ℝ] U) (Y : V → Ω → G →L[ℝ] V) (n : V → Ω → ℤ)
    (hB : AnalyticAt ℝ B o) (h₀ : B o = 0)
    (hA : AnalyticAt ℝ A o) (hC : AnalyticAt ℝ C o)
    (he : ∀ᶠ v in 𝓝 o,
      Integrable (fun i => L.comp (Y v i)) μ ∧
      Integrable (fun i => paid (Y v i) (B v) (n v i)) μ ∧
      (∫ i, L.comp (Y v i) ∂μ) = A v ∧
      (∫ i, paid (Y v i) (B v) (n v i) ∂μ) = C v) :
    let D := fun v => ∫ i, L.comp (folded (Y v i) (B v) (n v i)) ∂μ
    AnalyticAt ℝ D o ∧ ∀ᶠ v in 𝓝 o, D v + (L.comp (C v)).comp (B v) = A v := by
  intro D
  have hi : IsUnit (1+B o) := by rw [h₀,add_zero]; exact isUnit_one
  have hu : ∀ᶠ v in 𝓝 o, IsUnit (1+B v) :=
    (hB.continuousAt.const_add 1).eventually (Units.isOpen.mem_nhds hi)
  have hh : ∀ᶠ v in 𝓝 o, D v + (L.comp (C v)).comp (B v) = A v := by
    filter_upwards [hu,he] with v hv he'
    obtain ⟨ht,hc,ha,hc'⟩ := he'
    rw [← hc',← ha]
    exact (integral L (Y v) (n v) hv ht hc).2
  have hd : AnalyticAt ℝ (fun v => A v - (L.comp (C v)).comp (B v)) o :=
    hA.sub (analytic_comp (analytic_comp analyticAt_const hC) hB)
  exact ⟨hd.congr (hh.mono fun _ h => (eq_sub_of_add_eq h).symm),hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Phase
end
