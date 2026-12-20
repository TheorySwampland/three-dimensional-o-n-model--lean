module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.AngleNorm
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-! On almost every transverse slice, the joint density is a nonnegative
multiple of the even conditional density. A zero marginal contributes
the zero profile independently of the choice of conditional law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory ProbabilityTheory Filter Set Real
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

abbrev frameHaar : Measure (TransverseTorus × UnitAddCircle) :=
  (torusHaar (Fin 2)).prod phaseHaar

def frameDensity (μ : Measure (TransverseTorus × UnitAddCircle))
    (z : TransverseTorus × UnitAddCircle) : ℝ :=
  (μ.rnDeriv frameHaar z).toReal

theorem frameDensity_decompose (μ : Measure (TransverseTorus × UnitAddCircle))
    [IsFiniteMeasure μ] :
    ∀ᵐ q ∂torusHaar (Fin 2), ∀ᵐ t ∂phaseHaar, frameDensity μ (q,t) =
      (μ.fst.rnDeriv (torusHaar (Fin 2)) q).toReal *
        ((μ.condKernel q).rnDeriv phaseHaar t).toReal := by
  let η := Kernel.const TransverseTorus phaseHaar
  have he := rnDeriv_measure_compProd μ.fst (torusHaar (Fin 2)) μ.condKernel η
  simp only [η,μ.disintegrate μ.condKernel,Measure.compProd_const] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with q hq
  have hq' : μ.condKernel.rnDeriv η q =ᵐ[phaseHaar] (μ.condKernel q).rnDeriv phaseHaar :=
    Kernel.rnDeriv_eq_rnDeriv_measure (κ := μ.condKernel) (η := η) (a := q)
  filter_upwards [hq,hq'] with t ht ht'
  exact (congrArg ENNReal.toReal ht).trans
    (by rw [ENNReal.toReal_mul,← ht'])

/-- Positive angles are the only ones needed for comparisons. -/
def HasAngularProfile (W : UnitAddCircle → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ x, 0 ≤ g x) ∧ AntitoneOn g (Ioc 0 π) ∧
    MonotoneOn (fun x => x^2*g x) (Ioc 0 π) ∧
    ∀ᵐ t ∂phaseHaar, W t = g (angleNorm t)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ρ : ProbabilityMeasure FrequencyTorus} {u : Fin 2 → Site} {v : Site}

theorem FrameReflection.angular_profile (h : FrameReflection ν u v)
    (hρ : RepresentsSpinCorrelation ν ρ) (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) :
    let μ := (frameLaw ρ u v).toMeasure
    ∀ᵐ q ∂torusHaar (Fin 2), HasAngularProfile (fun t => frameDensity μ (q,t)) := by
  let μ := (frameLaw ρ u v).toMeasure
  have he := Measure.ae_rnDeriv_ne_zero_imp_of_ae (torusHaar (Fin 2))
    (h.conditional_phaseLaw hρ hr hs)
  filter_upwards [he,frameDensity_decompose μ] with q hq hd
  by_cases hz : μ.fst.rnDeriv (torusHaar (Fin 2)) q = 0
  · refine ⟨fun _ => 0,fun _ => le_rfl,fun _ _ _ _ _ => le_rfl,?_,?_⟩
    · intro x _ y _ _
      simp
    · filter_upwards [hd] with t ht
      rw [ht,hz,ENNReal.toReal_zero,zero_mul]
  obtain ⟨g,hg,hcond⟩ := hq hz
  let c := (μ.fst.rnDeriv (torusHaar (Fin 2)) q).toReal * (2*π)
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨fun x => c*g x,fun x => mul_nonneg hc (hg.nonneg x),?_,?_,?_⟩
  · exact fun _ hx _ hy hxy => mul_le_mul_of_nonneg_left (hg.decreasing hx hy hxy) hc
  · intro x hx y hy hxy
    simpa only [mul_left_comm c] using mul_le_mul_of_nonneg_left (hg.weighted hx hy hxy) hc
  · filter_upwards [hd,hg.derivative] with t ht ht'
    rw [ht,hcond,ht',← mul_assoc]

theorem HasAngularProfile.compare {W : UnitAddCircle → ℝ} (h : HasAngularProfile W) :
    ∀ᵐ x ∂phaseHaar, ∀ᵐ y ∂phaseHaar,
      W x ≤ W y * (max 1 (angleNorm y / angleNorm x))^2 := by
  obtain ⟨g,hg,hd,hw,he⟩ := h
  have h0 : ∀ᵐ t ∂phaseHaar, t ≠ 0 := by simp [ae_iff]
  filter_upwards [he,h0] with x hx hx'
  filter_upwards [he,h0] with y hy hy'
  rw [hx,hy]
  have hp := angleNorm_pos hx'
  have hq := angleNorm_pos hy'
  have h1 : angleNorm x ∈ Ioc (0:ℝ) π := ⟨hp,angleNorm_le x⟩
  have h2 : angleNorm y ∈ Ioc (0:ℝ) π := ⟨hq,angleNorm_le y⟩
  rcases le_total (angleNorm y) (angleNorm x) with hxy | hxy
  · rw [max_eq_left ((div_le_one hp).mpr hxy),one_pow,mul_one]
    exact hd h2 h1 hxy
  · rw [max_eq_right ((one_le_div hp).mpr hxy),div_pow,← mul_div_assoc,
      le_div_iff₀ (by positivity),mul_comm,mul_comm (g _)]
    exact hw h1 h2 hxy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
