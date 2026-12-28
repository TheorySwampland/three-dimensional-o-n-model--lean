module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.RawArray

/-! Bounds on the marked changes before the internal and cubic averages.
Only boundedness at each fixed mesh is needed for those averages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory


variable {Ξ : Type*} [MeasurableSpace Ξ] {π : Measure Ξ} [IsProbabilityMeasure π]
    {ν : Grid.Law} {r : ℕ} {H ρ : ℝ} {X : Ξ → Site → Observable}

theorem PlanBound.raw (h : PlanBound π ν r X H) (hρ : 0 ≤ ρ)
    (hb : ∀ u ∈ box r, ∃ C : ℝ, ∀ ξ σ, |X ξ u σ| ≤ C) :
    RawArrayBound ν r (restore π ρ X) (ρ * H) := by
  refine ⟨mul_nonneg hρ h.nonneg,fun _ hu => h.inBox ρ hu,?_,fun _ hu => h.mean_zero ρ hu,
    fun _ hu => h.flip ρ hu,fun _ hu => h.integrable_restore ρ hu,h.mass_restore hρ,
    fun i => (h.first_estimate hρ i).1,fun i => (h.first_estimate hρ i).2⟩
  intro u hu
  obtain ⟨C,hC⟩ := hb u hu
  refine ⟨(h.inBox ρ hu).measurable,ρ * C,fun σ => ?_⟩
  simp only [restore,mean,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hρ]
  refine mul_le_mul_of_nonneg_left ?_ hρ
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := π) (f := fun ξ => X ξ u σ) (C := C)
      (.of_forall fun ξ => (Real.norm_eq_abs _).trans_le (hC ξ σ))

variable {W V : Site → Observable} {H' : ℝ}

theorem RawArrayBound.sub (h : RawArrayBound ν r W H) (g : RawArrayBound ν r V H') :
    RawArrayBound ν r (W - V) (H + H') := by
  refine ⟨add_nonneg h.nonneg g.nonneg, fun u hu =>
    (h.localize u hu).sub (g.localize u hu), fun u hu =>
      (h.bounded u hu).sub (g.bounded u hu), ?_, ?_,
    fun u hu => (h.free u hu).sub (g.free u hu), ?_, ?_, ?_⟩
  · intro u hu
    simp only [Pi.sub_apply]
    rw [integral_sub ((h.localize u hu).memLp.integrable (by norm_num))
      ((g.localize u hu).memLp.integrable (by norm_num)), h.centered u hu, g.centered u hu,
      sub_zero]
  · intro u hu σ
    simp only [Pi.sub_apply, h.flip u hu, g.flip u hu]
  · refine le_trans ?_ (add_le_add h.mass g.mass)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [← integral_add (h.free u hu).abs (g.free u hu).abs]
    exact integral_mono ((h.free u hu).sub (g.free u hu)).abs
      ((h.free u hu).abs.add (g.free u hu).abs) fun σ => abs_sub _ _
  · intro i
    rw [first_sub]
    exact (h.sixth i).sub (g.sixth i)
  · intro i
    rw [first_sub, add_mul]
    exact (lpNorm_sub_le (h.sixth i) (by norm_num)).trans (add_le_add (h.first_le i) (g.first_le i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
