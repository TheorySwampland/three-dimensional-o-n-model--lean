module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Step
import UniqueCFT.Entropy.Kosaki.ComplexVector

/-! # The plane transfer realizes all positive integer time translations -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory StatisticalMechanics CenterPlane
open Stiffness.Markov (level lower upper)
open NonGaussian (betaChi)
open UniqueCFT.Entropy.Kosaki
open scoped InnerProductSpace

local notation "Config" => SpinConfiguration 2
local notation "mLower" => observed 2 (lower 0 0)
local notation "mUpper" => observed 2 (upper 0 0)
variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

private theorem timeTranslate_mem (m : ℤ) (x : Whole ν) {A : Set Site}
    (hA : ∀ j ∈ level 0 0, (Pi.single 0 m : Site) + j ∈ A) :
    timeTranslate hν m x.val ∈ lpMeas ℂ ℂ (observed 2 A) 2 ν.toMeasure := by
  obtain ⟨g,hg,hx⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp x.property
  have hp := Thermal.Bond.shift_preserves hν (Pi.single 0 m)
  have hm : Measurable[observed 2 A] (g ∘ shift (Pi.single 0 m)) := by
    apply measurable_observed ((hg.measurable.mono Recovery.Plane.face_le le_rfl).comp hp.measurable)
    intro σ τ h
    exact dependsOn_of_observed hg.measurable fun j hj => h _ (hA j hj)
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,hm.stronglyMeasurable,
    (timeTranslate_ae hν m x.val).trans (hp.quasiMeasurePreserving.ae_eq_comp hx)⟩

include hν in
private theorem lower_projection_real {u : Lp ℝ 2 ν.toMeasure}
    (hu : u ∈ lpMeas ℝ ℝ mUpper 2 ν.toMeasure) :
    (condExpL2 ℝ ℝ (observed_le 2 (lower 0 0)) u).val =
      (condExpL2 ℝ ℝ Recovery.Plane.face_le u).val := by
  obtain ⟨g,hg,hu⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hu
  have hgLp := (Lp.memLp u).ae_eq hu
  have he : hgLp.toLp g = u := Lp.ext (hgLp.coeFn_toLp.trans hu.symm)
  have ha := hgLp.condExpL2_ae_eq_condExp (𝕜 := ℝ) (observed_le 2 (lower 0 0))
  have hb := hgLp.condExpL2_ae_eq_condExp (𝕜 := ℝ) Recovery.Plane.face_le
  rw [he] at ha hb
  exact Lp.ext (ha.trans ((Stiffness.Markov.given_lower NonGaussian.Threshold.betaChi_pos
    (Recovery.Plane.phase hν) 0 0 (hgLp.integrable one_le_two) hg).trans hb.symm))

include hν in
private theorem lower_projection {u : Lp ℂ 2 ν.toMeasure}
    (hu : u ∈ lpMeas ℂ ℂ mUpper 2 ν.toMeasure) :
    (condExpL2 ℂ ℂ (observed_le 2 (lower 0 0)) u).val =
      (condExpL2 ℂ ℂ Recovery.Plane.face_le u).val := by
  let : Fact (mLower ≤ inferInstanceAs (MeasurableSpace Config)) := ⟨observed_le 2 (lower 0 0)⟩
  let : Fact (Recovery.Plane.face ≤ inferInstanceAs (MeasurableSpace Config)) := ⟨Recovery.Plane.face_le⟩
  change (lpMeas ℂ ℂ mLower 2 ν.toMeasure).starProjection u =
    (lpMeas ℂ ℂ Recovery.Plane.face 2 ν.toMeasure).starProjection u
  have hr {v : Lp ℝ 2 ν.toMeasure} (hv : v ∈ lpMeas ℝ ℝ mUpper 2 ν.toMeasure) :
      (lpMeas ℝ ℝ mLower 2 ν.toMeasure).starProjection v =
        (lpMeas ℝ ℝ Recovery.Plane.face 2 ν.toMeasure).starProjection v :=
    lower_projection_real hν hv
  rw [← complexVector_parts u]
  simp only [map_add,map_smul,complexVector_project,hr (realPart_mem hu),hr (imagPart_mem hu)]

/-- Compressing translation through any nonnegative number of steps gives the
corresponding power of the one-step transfer. -/
theorem forward_pow (m : ℕ) (x : Whole ν) : (forward hν ^ m) x =
    (lpMeas ℂ ℂ Recovery.Plane.face 2 ν.toMeasure).orthogonalProjectionOnto
      (timeTranslate hν (m : ℤ) x.val) := by
  let P := lpMeas ℂ ℂ Recovery.Plane.face 2 ν.toMeasure
  induction m with
  | zero =>
    rw [pow_zero,Nat.cast_zero,timeTranslate_zero]
    exact (P.orthogonalProjectionOnto_mem_subspace_eq_self x).symm
  | succ m ih =>
    rw [pow_succ']
    change forward hν ((forward hν ^ m) x) = _
    rw [ih,forward_apply]
    apply ext_inner_right ℂ
    intro y
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    have hshift (u : Lp ℂ 2 ν.toMeasure) :
        inner ℂ (timeTranslate hν 1 u) y.val = inner ℂ u (timeTranslate hν (-1) y.val) := by
      have h := (timeTranslate hν 1).inner_map_map u (timeTranslate hν (-1) y.val)
      rwa [timeTranslate_add,show (1:ℤ) + -1 = 0 by norm_num,timeTranslate_zero] at h
    let u := timeTranslate hν (m : ℤ) x.val
    let v := timeTranslate hν (-1) y.val
    have hu : u ∈ lpMeas ℂ ℂ mUpper 2 ν.toMeasure := timeTranslate_mem hν _ x fun j hj => by
      change 0 ≤ ((Pi.single 0 (m : ℤ) : Site) + j) 0
      simp [show j 0 = 0 from hj]
    have hv : v ∈ lpMeas ℂ ℂ mLower 2 ν.toMeasure := timeTranslate_mem hν _ y fun j hj => by
      change ((Pi.single 0 (-1) : Site) + j) 0 ≤ 0
      simp [show j 0 = 0 from hj]
    let : Fact (mLower ≤ inferInstanceAs (MeasurableSpace Config)) := ⟨observed_le 2 (lower 0 0)⟩
    let Q := lpMeas ℂ ℂ mLower 2 ν.toMeasure
    have hp : Q.starProjection u = P.starProjection u := lower_projection hν hu
    have hpair : inner ℂ u v = inner ℂ (P.starProjection u) v := by
      rw [← hp,Submodule.inner_starProjection_left_eq_right,Q.starProjection_eq_self_iff.mpr hv]
    change inner ℂ (timeTranslate hν 1 (P.starProjection u)) y.val = _
    rw [hshift,show timeTranslate hν (-1) y.val = v from rfl,← hpair]
    rw [show v = timeTranslate hν (-1) y.val from rfl,← hshift,timeTranslate_add]
    rw [Nat.cast_succ,add_comm (m : ℤ) 1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
