module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scale.Definition

/-! The Jacobian for all radii in the first layer, and the sampling
order that leaves exactly one radial and one angular integral at the end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scale

open MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side Vertex Pos)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype E]

def area (T : Side E → ℝ) : ℝ := ∏ i, 2 * Real.pi * T i

theorem area_pos {T : Side E → ℝ} (ht : Pos T) : 0 < area T :=
  Finset.prod_pos fun _ _ => mul_pos (mul_pos zero_lt_two Real.pi_pos) (ht _)

theorem integral_radii (F : (Side E → ℝ) → ℝ≥0∞) :
    ∫⁻ T, F T ∂Measure.pi (fun _ => Normal.radial) =
      ∫⁻ T in {T : Side E → ℝ | Pos T}, ENNReal.ofReal (area T) * F T := by
  let d (r : ℝ) := ENNReal.ofReal (2 * Real.pi * r)
  let μ := (volume : Measure ℝ).restrict (Set.Ioi 0)
  have hm : Measurable d := by unfold d; fun_prop
  have hp : SigmaFinite (μ.withDensity d) := inferInstanceAs (SigmaFinite Normal.radial)
  have hpi := Stiffness.Predict.pi_withDensity
    (μ := fun _ : Side E => μ) (f := fun _ => d) (fun _ => hm)
  have hdom : (Measure.pi fun _ : Side E => μ) =
      volume.restrict {T : Side E → ℝ | Pos T} := by
    have hs : {T : Side E → ℝ | Pos T} = Set.univ.pi fun _ => Set.Ioi 0 := by
      ext T
      simp [Pos]
    rw [hs, volume_pi, Measure.restrict_pi_pi]
  change ∫⁻ T, F T ∂Measure.pi (fun _ => μ.withDensity d) = _
  have hd : Measurable (fun T : Side E → ℝ => ∏ i, d (T i)) :=
    Finset.measurable_fun_prod _ fun i _ => hm.comp (measurable_pi_apply i)
  rw [hpi, hdom, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
    hd.aemeasurable (ae_of_all _ fun _ => ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)]
  refine setLIntegral_congr_fun (Shift.measurable_pos E) fun T ht => ?_
  rw [Pi.mul_apply, area, ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    (mul_pos (mul_pos zero_lt_two Real.pi_pos) (ht i)).le)]

variable [Fintype V]

theorem disintegrate {F : Profile N V E × (Table V E → Circle) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂law N V E) =
      ∫⁻ q, ∫⁻ U, ∫⁻ ψ, ∫⁻ T in {T : Side E → ℝ | Pos T},
        ∫⁻ θ, ENNReal.ofReal (area T) * F (fill q U T,joinLeft ψ θ)
          ∂XY.product (Vertex V E) ∂volume ∂XY.product (Vertex V E)
          ∂Measure.pi (fun _ => Normal.radial) ∂outside N V E := by
  let β := Measure.pi fun _ : Branch E => Normal.radial
  let γ := XY.product (Table V E)
  have he := (measurePreserving_prodAssoc (outside N V E) β γ).symm
  rw [show law N V E = ((outside N V E).prod β).prod γ from rfl,
    ← he.lintegral_comp hF, lintegral_prod (fun z => F (MeasurableEquiv.prodAssoc.symm z))
      (hF.comp he.measurable).aemeasurable]
  refine lintegral_congr fun q => ?_
  let H (z : (Branch E → ℝ) × (Table V E → Circle)) := F ((q,z.1),z.2)
  have hH : Measurable H := hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  refine (split_integral Normal.radial XY.uniform hH).trans ?_
  refine lintegral_congr fun U => lintegral_congr fun ψ => ?_
  rw [integral_radii]
  refine lintegral_congr fun T => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scale
end
