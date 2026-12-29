module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Step.Markov
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Bound.Conditional

/-! The integer transfer advances the projection of a future reading
through a time interval with no insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (lower upper)
open Scaling.Equator.Loop.Time.Light.Plane
  (Whole forward forward_pow timeTranslate timeTranslate_ae timeTranslate_add timeTranslate_zero)
open scoped ComplexInnerProductSpace

local notation "Config" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

include hν in
theorem cross_inner {u v : Lp ℂ 2 ν.toMeasure}
    (hu : u ∈ lpMeas ℂ ℂ (observed 2 (lower 0 0)) 2 ν.toMeasure)
    (hv : v ∈ lpMeas ℂ ℂ (observed 2 (upper 0 0)) 2 ν.toMeasure) :
    ⟪u,v⟫ = ⟪u,(project v).val⟫ := by
  let : Fact (observed 2 (lower 0 0) ≤ inferInstanceAs (MeasurableSpace Config)) :=
    ⟨observed_le 2 (lower 0 0)⟩
  let Q := lpMeas ℂ ℂ (observed 2 (lower 0 0)) 2 ν.toMeasure
  obtain ⟨V,hm,hv'⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hv
  have hmem := (Lp.memLp v).ae_eq hv'
  have he : hmem.toLp V = v := Lp.ext (hmem.coeFn_toLp.trans hv'.symm)
  have hl := hmem.condExpL2_ae_eq_condExp (𝕜 := ℂ) (observed_le 2 (lower 0 0))
  have hf := hmem.condExpL2_ae_eq_condExp (𝕜 := ℂ) face_le
  rw [he] at hl hf
  have hp : Q.starProjection v = (project v).val := Lp.ext
    (hl.trans ((Mirror.mean_half hν (b := false) (hmem.integrable one_le_two) hm.measurable).trans hf.symm))
  rw [← hp,← Submodule.inner_starProjection_left_eq_right,Q.starProjection_eq_self_iff.mpr hu]

theorem translate_inner (m : ℤ) (u v : Lp ℂ 2 ν.toMeasure) :
    ⟪u,timeTranslate hν m v⟫ = ⟪timeTranslate hν (-m) u,v⟫ := by
  have h := (timeTranslate hν m).inner_map_map (timeTranslate hν (-m) u) v
  rwa [timeTranslate_add,add_neg_cancel,timeTranslate_zero] at h

private theorem translate_past (m : ℕ) (u : Whole ν) :
    timeTranslate hν (-(m:ℤ)) u.val ∈ lpMeas ℂ ℂ (observed 2 (lower 0 0)) 2 ν.toMeasure := by
  obtain ⟨U,hm,hu⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp u.property
  have hm' : Measurable[observed 2 (lower 0 0)] (translate (-(m:ℤ)) U) := by
    apply translate_read (-(m:ℤ)) hm.measurable
    intro x hx
    change ((Pi.single 0 (-(m:ℤ)) : Site) + x) 0 ≤ 0
    simp [show x 0 = 0 from hx]
  have hp := Scaling.Thermal.Bond.shift_preserves hν (Pi.single 0 (-(m:ℤ)))
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,hm'.stronglyMeasurable,
    (timeTranslate_ae hν _ u.val).trans (hp.quasiMeasurePreserving.ae_eq_comp hu)⟩

theorem future_project (m : ℕ) {v : Lp ℂ 2 ν.toMeasure}
    (hv : v ∈ lpMeas ℂ ℂ (observed 2 (upper 0 0)) 2 ν.toMeasure) :
    project (timeTranslate hν m v) = (forward hν ^ m) (project v) := by
  apply ext_inner_left ℂ
  intro u
  rw [forward_pow]
  change ⟪u,project (timeTranslate hν m v)⟫ = ⟪u,project (timeTranslate hν m (project v).val)⟫
  rw [project_inner,project_inner,translate_inner,translate_inner]
  exact cross_inner hν (translate_past hν m u) hv

theorem future_read (m : ℕ) (V : Config → ℂ) {A : Set Site}
    (hV : Measurable[observed 2 (upper 0 0)] V) (hb : Bounded V)
    (hA : Measurable[observed 2 A] (translate m V)) :
    project (readLp ν (translate m V) hA (hb.comp _)) =
      (forward hν ^ m) (project (readLp ν V hV hb)) := by
  rw [readLp_translate hν]
  exact future_project hν m (mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨V,hV.stronglyMeasurable,readLp_ae ν V hV hb⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time
end
