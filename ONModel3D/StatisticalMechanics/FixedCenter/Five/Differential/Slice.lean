module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Convolution
import ONModel3D.StatisticalMechanics.Stiffness.Mark.Angle

/-! A rectangular box can be resampled in a single coordinate using an
independent uniform share. This also slices almost-everywhere statements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential

open MeasureTheory Function Set Slope Transport
open scoped unitInterval

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
local notation "E" => (ι → ℝ)
local notation "U" => Icc (0 : ℝ) 1

omit [Fintype ι] in
theorem update_mem {x : E} (hx : x ∈ Icc 0 d) {i : ι} {t : ℝ} (ht : t ∈ Icc 0 (d i)) :
    update x i t ∈ Icc 0 d := by
  rw [← pi_univ_Icc] at hx ⊢
  intro j hj
  by_cases h : j = i
  · subst j
    simpa only [update_self, Pi.zero_apply] using ht
  · rw [update_of_ne h]
    exact hx j hj

/-- Uniform volume on the unnormalized box is unchanged by resampling a share. -/
theorem preserving_line (hd : ∀ i, 0 < d i) (i : ι) :
    MeasurePreserving (fun z : E × ℝ => line d z.1 i z.2)
      ((volume.restrict (Icc 0 d)).prod (volume.restrict U)) (volume.restrict (Icc 0 d)) := by
  let T := Split.x d
  let R (z : E × ℝ) := line d z.1 i z.2
  have hR : Measurable R := by
    have h : Continuous R :=
      continuous_fst.update i (continuous_snd.const_mul (d i))
    exact h.measurable
  have hT : MeasurePreserving T volume (volume.map T) := ⟨(Split.x_cont d).measurable, rfl⟩
  have hP := hT.prod unitInterval.measurePreserving_subtypeVal
  have hU : MeasurePreserving (fun z : (ι → I) × I => update z.1 i z.2)
      (volume.prod volume) volume := by
    rw [volume_pi]
    exact Stiffness.Mark.measurePreserving_update _ i
  have he : R ∘ Prod.map T (Subtype.val : I → ℝ) =
      T ∘ (fun z : (ι → I) × I => update z.1 i z.2) := by
    funext z j
    by_cases h : j = i
    · subst j
      simp [R, T, line, Split.x]
    · simp [R, T, line, Split.x, h]
  rw [Heat.volume_box hd, Measure.prod_smul_left]
  refine MeasurePreserving.smul_measure ⟨hR, ?_⟩ _
  change ((volume.map T).prod (volume.restrict I)).map R = volume.map T
  rw [← hP.map_eq, Measure.map_map hR hP.measurable, he]
  exact (hT.comp hU).map_eq

theorem ae_line (hd : ∀ i, 0 < d i) (i : ι) {P : E → Prop}
    (h : ∀ᵐ x ∂volume.restrict (Icc 0 d), P x) :
    ∀ᵐ x ∂volume.restrict (Icc 0 d), ∀ᵐ t ∂volume.restrict U, P (line d x i t) :=
  Measure.ae_ae_of_ae_prod ((preserving_line hd i).quasiMeasurePreserving.ae h)

theorem integral_line (hd : ∀ i, 0 < d i) (i : ι) {f : E → ℝ}
    (hf : IntegrableOn f (Icc 0 d)) :
    (∫ x in Icc 0 d, f x) = ∫ x in Icc 0 d, ∫ t in U, f (line d x i t) := by
  have h := preserving_line hd i
  have h1 := h.integrable_comp_of_integrable hf
  have h2 := integral_map h.measurable.aemeasurable (f := f)
    (by rw [h.map_eq]; exact hf.aestronglyMeasurable)
  rw [h.map_eq] at h2
  exact h2.trans (integral_prod _ h1)

omit [DecidableEq ι] in
theorem integrable_density_iff {p f : E → ℝ} {μ : Measure E} (hp : HasDensity (Icc 0 d) p μ) :
    Integrable f μ ↔ IntegrableOn (fun x => p x * f x) (Icc 0 d) := by
  rw [hp.eq, integrable_withDensity_iff_integrable_smul₀'
    (hp.continuousOn.aemeasurable measurableSet_Icc).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [ENNReal.toReal_ofReal (hp.pos x hx).le, smul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential
end
