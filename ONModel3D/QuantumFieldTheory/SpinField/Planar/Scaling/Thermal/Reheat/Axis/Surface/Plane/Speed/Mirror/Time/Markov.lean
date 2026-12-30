module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Time.Block

/-! The integer clock projects arbitrary translated future readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Time

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open CenterPlane
open Stiffness.Markov (level lower upper mirror reindex)
open scoped ComplexConjugate ComplexInnerProductSpace

open Recovery.Plane (face face_le)
open Recovery.Plane.Sheet.Mirror.Time (Bounded bounded_memLp readLp readLp_ae project
  translate translate_read translate_upper translate_lower project_inner project_ext
  project_test project_one readLp_inner future_at_zero read_future_after)

variable (β : Band)
local notation "ρ" => (XY.freeState β)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)

theorem readLp_translate
    (m : ℤ) (F : Config → ℂ) {A B : Set Site}
    (hF : Measurable[observed 2 A] F) (hB : Measurable[observed 2 B] (translate m F))
    (hb : Bounded F) :
    readLp ρ (translate m F) hB (hb.comp _) = timeTranslate β m (readLp ρ F hF hb) := by
  have hp := shift_preserves β (Pi.single 0 m)
  exact Lp.ext ((readLp_ae ρ _ hB _).trans
    (((timeTranslate_ae β m _).trans (hp.quasiMeasurePreserving.ae_eq_comp (readLp_ae ρ F hF hb))).symm))

theorem cross_inner {u v : Lp ℂ 2 μ}
    (hu : u ∈ lpMeas ℂ ℂ (observed 2 (lower 0 0)) 2 μ)
    (hv : v ∈ lpMeas ℂ ℂ (observed 2 (upper 0 0)) 2 μ) :
    ⟪u,v⟫ = ⟪u,(project v).val⟫ := by
  let : Fact (observed 2 (lower 0 0) ≤ inferInstanceAs (MeasurableSpace Config)) :=
    ⟨observed_le 2 (lower 0 0)⟩
  let Q := lpMeas ℂ ℂ (observed 2 (lower 0 0)) 2 μ
  obtain ⟨V,hm,hv'⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hv
  have hmem := (Lp.memLp v).ae_eq hv'
  have he : hmem.toLp V = v := Lp.ext (hmem.coeFn_toLp.trans hv'.symm)
  have hl := hmem.condExpL2_ae_eq_condExp (𝕜 := ℂ) (observed_le 2 (lower 0 0))
  have hf := hmem.condExpL2_ae_eq_condExp (𝕜 := ℂ) face_le
  rw [he] at hl hf
  have hp : Q.starProjection v = (project v).val := Lp.ext
    (hl.trans ((mean_half β (b := false) (hmem.integrable one_le_two) hm.measurable).trans hf.symm))
  rw [← hp,← Submodule.inner_starProjection_left_eq_right,Q.starProjection_eq_self_iff.mpr hu]

theorem translate_inner (m : ℤ) (u v : Lp ℂ 2 μ) :
    ⟪u,timeTranslate β m v⟫ = ⟪timeTranslate β (-m) u,v⟫ := by
  have h := (timeTranslate β m).inner_map_map (timeTranslate β (-m) u) v
  rwa [timeTranslate_add,add_neg_cancel,timeTranslate_zero] at h

private theorem translate_past (m : ℕ) (u : Whole β) :
    timeTranslate β (-(m:ℤ)) u.val ∈ lpMeas ℂ ℂ (observed 2 (lower 0 0)) 2 μ := by
  obtain ⟨U,hm,hu⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp u.property
  have hm' : Measurable[observed 2 (lower 0 0)] (translate (-(m:ℤ)) U) := by
    apply translate_read (-(m:ℤ)) hm.measurable
    intro x hx
    change ((Pi.single 0 (-(m:ℤ)) : Site) + x) 0 ≤ 0
    simp [show x 0 = 0 from hx]
  have hp := shift_preserves β (Pi.single 0 (-(m:ℤ)))
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,hm'.stronglyMeasurable,
    (timeTranslate_ae β _ u.val).trans (hp.quasiMeasurePreserving.ae_eq_comp hu)⟩

theorem future_project (m : ℕ) {v : Lp ℂ 2 μ}
    (hv : v ∈ lpMeas ℂ ℂ (observed 2 (upper 0 0)) 2 μ) :
    project (timeTranslate β m v) = (forward β ^ m) (project v) := by
  apply ext_inner_left ℂ
  intro u
  rw [forward_pow]
  change ⟪u,project (timeTranslate β m v)⟫ = ⟪u,project (timeTranslate β m (project v).val)⟫
  rw [project_inner,project_inner,translate_inner,translate_inner]
  exact cross_inner β (translate_past β m u) hv

theorem future_read (m : ℕ) (V : Config → ℂ) {A : Set Site}
    (hV : Measurable[observed 2 (upper 0 0)] V) (hb : Bounded V)
    (hA : Measurable[observed 2 A] (translate m V)) :
    project (readLp ρ (translate m V) hA (hb.comp _)) =
      (forward β ^ m) (project (readLp ρ V hV hb)) := by
  rw [readLp_translate β]
  exact future_project β m (mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨V,hV.stronglyMeasurable,readLp_ae ρ V hV hb⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Time
end
