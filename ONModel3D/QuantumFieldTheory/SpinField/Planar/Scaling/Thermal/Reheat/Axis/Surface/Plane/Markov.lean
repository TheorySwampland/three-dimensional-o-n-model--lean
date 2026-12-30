module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Step
import UniqueCFT.Entropy.Kosaki.ComplexVector

/-! On every temperature row, taking a power of the positive transfer
amounts to translating through twice as many levels and then compressing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open CenterPlane
open Stiffness.Markov (level lower upper)
open UniqueCFT.Entropy.Kosaki

local notation "mLower" => observed 2 (lower 0 0)
local notation "mUpper" => observed 2 (upper 0 0)
variable (β : Band)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)

private theorem timeTranslate_mem (m : ℤ) (x : Whole β) {A : Set Site}
    (hA : ∀ j ∈ level 0 0, (Pi.single 0 m : Site) + j ∈ A) :
    timeTranslate β m x.val ∈ lpMeas ℂ ℂ (observed 2 A) 2 μ := by
  obtain ⟨g,hg,hx⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp x.property
  have hp := shift_preserves β (Pi.single 0 m)
  have hm : Measurable[observed 2 A] (g ∘ shift (Pi.single 0 m)) := by
    apply measurable_observed ((hg.measurable.mono Recovery.Plane.face_le le_rfl).comp hp.measurable)
    intro σ τ h
    exact dependsOn_of_observed hg.measurable fun j hj => h _ (hA j hj)
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,hm.stronglyMeasurable,
    (timeTranslate_ae β m x.val).trans (hp.quasiMeasurePreserving.ae_eq_comp hx)⟩

private theorem lower_projection_real {u : Lp ℝ 2 μ}
    (hu : u ∈ lpMeas ℝ ℝ mUpper 2 μ) :
    (condExpL2 ℝ ℝ (observed_le 2 (lower 0 0)) u).val =
      (condExpL2 ℝ ℝ Recovery.Plane.face_le u).val := by
  obtain ⟨g,hg,hu⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hu
  have hgLp := (Lp.memLp u).ae_eq hu
  have he : hgLp.toLp g = u := Lp.ext (hgLp.coeFn_toLp.trans hu.symm)
  have ha := hgLp.condExpL2_ae_eq_condExp (𝕜 := ℝ) (observed_le 2 (lower 0 0))
  have hb := hgLp.condExpL2_ae_eq_condExp (𝕜 := ℝ) Recovery.Plane.face_le
  rw [he] at ha hb
  exact Lp.ext (ha.trans ((Stiffness.Markov.given_lower (positive β)
    (phase β) 0 0 (hgLp.integrable one_le_two) hg).trans hb.symm))

private theorem lower_projection {u : Lp ℂ 2 μ}
    (hu : u ∈ lpMeas ℂ ℂ mUpper 2 μ) :
    (condExpL2 ℂ ℂ (observed_le 2 (lower 0 0)) u).val =
      (condExpL2 ℂ ℂ Recovery.Plane.face_le u).val := by
  let : Fact (mLower ≤ inferInstanceAs (MeasurableSpace Config)) := ⟨observed_le 2 (lower 0 0)⟩
  let : Fact (Recovery.Plane.face ≤ inferInstanceAs (MeasurableSpace Config)) := ⟨Recovery.Plane.face_le⟩
  change (lpMeas ℂ ℂ mLower 2 μ).starProjection u =
    (lpMeas ℂ ℂ Recovery.Plane.face 2 μ).starProjection u
  have hr {v : Lp ℝ 2 μ} (hv : v ∈ lpMeas ℝ ℝ mUpper 2 μ) :
      (lpMeas ℝ ℝ mLower 2 μ).starProjection v =
        (lpMeas ℝ ℝ Recovery.Plane.face 2 μ).starProjection v :=
    lower_projection_real β hv
  rw [← complexVector_parts u]
  simp only [map_add,map_smul,complexVector_project,hr (realPart_mem hu),hr (imagPart_mem hu)]

/-- Compressing translation through any nonnegative number of steps gives the
corresponding power of the one-step transfer. -/
theorem forward_pow (m : ℕ) (x : Whole β) : (forward β ^ m) x =
    (lpMeas ℂ ℂ Recovery.Plane.face 2 μ).orthogonalProjectionOnto
      (timeTranslate β (m : ℤ) x.val) := by
  let P := lpMeas ℂ ℂ Recovery.Plane.face 2 μ
  induction m with
  | zero =>
    rw [pow_zero,Nat.cast_zero,timeTranslate_zero]
    exact (P.orthogonalProjectionOnto_mem_subspace_eq_self x).symm
  | succ m ih =>
    rw [pow_succ']
    change forward β ((forward β ^ m) x) = _
    rw [ih,forward_apply]
    apply ext_inner_right ℂ
    intro y
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    have hshift (u : Lp ℂ 2 μ) :
        inner ℂ (timeTranslate β 1 u) y.val = inner ℂ u (timeTranslate β (-1) y.val) := by
      have h := (timeTranslate β 1).inner_map_map u (timeTranslate β (-1) y.val)
      rwa [timeTranslate_add,show (1:ℤ) + -1 = 0 by norm_num,timeTranslate_zero] at h
    let u := timeTranslate β (m : ℤ) x.val
    let v := timeTranslate β (-1) y.val
    have hu : u ∈ lpMeas ℂ ℂ mUpper 2 μ := timeTranslate_mem β _ x fun j hj => by
      change 0 ≤ ((Pi.single 0 (m : ℤ) : Site) + j) 0
      simp [show j 0 = 0 from hj]
    have hv : v ∈ lpMeas ℂ ℂ mLower 2 μ := timeTranslate_mem β _ y fun j hj => by
      change ((Pi.single 0 (-1) : Site) + j) 0 ≤ 0
      simp [show j 0 = 0 from hj]
    let : Fact (mLower ≤ inferInstanceAs (MeasurableSpace Config)) := ⟨observed_le 2 (lower 0 0)⟩
    let Q := lpMeas ℂ ℂ mLower 2 μ
    have hp : Q.starProjection u = P.starProjection u := lower_projection β hu
    have hpair : inner ℂ u v = inner ℂ (P.starProjection u) v := by
      rw [← hp,Submodule.inner_starProjection_left_eq_right,Q.starProjection_eq_self_iff.mpr hv]
    change inner ℂ (timeTranslate β 1 (P.starProjection u)) y.val = _
    rw [hshift,show timeTranslate β (-1) y.val = v from rfl,← hpair]
    rw [show v = timeTranslate β (-1) y.val from rfl,← hshift,timeTranslate_add]
    rw [Nat.cast_succ,add_comm (m : ℤ) 1]

theorem level (x : Whole β) (m : ℕ) :
    (step β ^ m) x =
      (lpMeas ℂ ℂ Recovery.Plane.face 2 μ).orthogonalProjectionOnto
        (timeTranslate β ((2*m : ℕ) : ℤ) x.val) := by
  rw [step,← sq,← pow_mul]
  exact forward_pow β _ x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
