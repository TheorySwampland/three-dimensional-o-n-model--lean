module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery.Gap

/-! The last display of continuity/resample.md. Domination for the
complementary weight ‖H‖ − H controls the weighted discrepancy by
the original one-site discrepancy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Activation (Record pr continuous_pr measurable_pr)
open Replacement (Controlled)
open scoped unitInterval Topology InnerProductSpace

variable {N : ℕ+} {i j : Fin N}

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {D : Finset Site} {H : C(Record i j,ℝ)} {F : Test D}

def siteTest (D : Finset Site) (x : Site) : Test D :=
  ⟨atSite D x,continuous_atSite D x⟩

theorem gap_weight_le (h : i ≠ j) (hb : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (hν : Controlled β ν) (H : C(Record i j,ℝ)) (hf : Monotone F) :
    gap i j β ν D H F ≤ ‖H‖ * gap i j β ν D 1 F := by
  have hh (U : Record i j) : 0 ≤ (‖H‖ • (1 : C(Record i j,ℝ)) - H) U := by
    simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
      smul_eq_mul,mul_one]
    exact sub_nonneg.mpr ((le_abs_self _).trans (H.norm_coe_le_norm _))
  have hd := gap_nonneg h hb hm hν hh hf
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hd
  exact sub_nonneg.mp hd

theorem gap_site_one (hs : Saturated i j β ν) (x : Site) :
    Tendsto (fun D => gap i j β ν D 1 (siteTest D x)) atTop (𝓝 0) := by
  have ht := (hs x).sub_const (∫ τ, (square i τ x).val ∂ν.toMeasure)
  rw [sub_self] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop ({x} : Finset Site)] with D hD
  have hx : x ∈ D := hD (Finset.mem_singleton_self _)
  rw [gap_eq]
  simp only [ContinuousMap.one_apply,one_mul,siteTest,ContinuousMap.coe_mk,atSite_window hx]

theorem gap_site (h : i ≠ j) (hb : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (hν : Controlled β ν) (hs : Saturated i j β ν) (hh : ∀ U, 0 ≤ H U) (x : Site) :
    Tendsto (fun D => gap i j β ν D H (siteTest D x)) atTop (𝓝 0) := by
  have ht := (gap_site_one hs x).const_mul ‖H‖
  rw [mul_zero] at ht
  exact squeeze_zero (fun D => gap_nonneg h hb hm hν hh (monotone_atSite D x))
    (fun D => gap_weight_le h hb hm hν H (monotone_atSite D x)) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery
end
