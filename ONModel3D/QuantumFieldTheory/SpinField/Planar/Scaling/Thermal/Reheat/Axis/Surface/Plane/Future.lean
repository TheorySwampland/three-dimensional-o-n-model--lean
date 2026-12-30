module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Markov
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Markov

/-! The actual finite-temperature plane is Markov on every row.
A future vector can be projected after the whole positive-time
word, including its discrete observations, has been formed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Recovery.Plane.Hole (Reading)
open Equator.Rigid.Special.Axis.Probe (measurable_value value_bound)
open Recovery.Plane (face face_le)
open Recovery.Plane.Sheet (mul mul_ae mul_norm mul_adjoint)
open Ultra

open CenterPlane
open Stiffness.Markov (lower upper)

local notation "pastInfo" => observed 2 (lower 0 0)
local notation "nextInfo" => observed 2 (upper 0 0)

variable (β : Band)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)
local notation "E" => lpMeas ℂ ℂ face 2 μ

abbrev futureSpace (β : Band) := lpMeas ℂ ℂ nextInfo 2 (XY.freeState β).toMeasure

def multiply (f : Reading) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  mul μ f.value (measurable_value f) (value_bound f)

theorem multiply_ae (f : Reading) (u : Lp ℂ 2 μ) :
    ⇑(multiply β f u) =ᵐ[μ] fun σ => (f.value σ : ℂ) * u σ :=
  mul_ae μ _ _ _ u

theorem multiply_mem (f : Reading) {A : Set Site} (hm : face ≤ observed 2 A)
    {u : Lp ℂ 2 μ} (hu : u ∈ lpMeas ℂ ℂ (observed 2 A) 2 μ) :
    multiply β f u ∈ lpMeas ℂ ℂ (observed 2 A) 2 μ := by
  obtain ⟨g,hg,h⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hu
  have hf := (Complex.continuous_ofReal.measurable.comp
    ((reading_face f).mono hm le_rfl)).stronglyMeasurable
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,hf.mul hg,?_⟩
  filter_upwards [multiply_ae β f u,h] with σ h₁ h₂
  rw [h₁,h₂]
  rfl

theorem cut_project (f : Reading) (u : Lp ℂ 2 μ) :
    cut β f ((E).orthogonalProjectionOnto u) =
      (E).orthogonalProjectionOnto (multiply β f u) := by
  apply ext_inner_left ℂ
  intro x
  change inner ℂ x ((E).orthogonalProjectionOnto (multiply β f ((E).starProjection u))) = _
  have hm : (multiply β f).adjoint = multiply β f := mul_adjoint μ _ _ _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    ← ContinuousLinearMap.adjoint_inner_left (multiply β f),
    ← ContinuousLinearMap.adjoint_inner_left (multiply β f),
    hm,← Submodule.inner_starProjection_left_eq_right,
    (E).starProjection_eq_self_iff.mpr (multiply_mem β f (A := Stiffness.Markov.level 0 0) le_rfl x.property)]

theorem face_future : face ≤ nextInfo := by
  apply observed_mono
  exact fun j hj => (show j 0 = 0 from hj).ge

theorem translate_future {u : Lp ℂ 2 μ} (hu : u ∈ futureSpace β) (m : ℕ) :
    timeTranslate β m u ∈ futureSpace β := by
  obtain ⟨g,hg,hx⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hu
  have hp := shift_preserves β (Pi.single 0 m)
  have hm : Measurable[nextInfo] (g ∘ shift (Pi.single 0 m)) := by
    apply measurable_observed
      ((hg.measurable.mono (observed_le 2 (upper 0 0)) le_rfl).comp hp.measurable)
    intro σ τ h
    apply dependsOn_of_observed hg.measurable
    intro j hj
    apply h
    change 0 ≤ ((Pi.single 0 (m : ℤ) : Site) + j) 0
    simpa using add_nonneg (Int.natCast_nonneg m) (show 0 ≤ j 0 from hj)
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,hm.stronglyMeasurable,
    (timeTranslate_ae β m u).trans (hp.quasiMeasurePreserving.ae_eq_comp hx)⟩

theorem step_project (m : ℕ) {u : Lp ℂ 2 μ} (hu : u ∈ futureSpace β) :
    (step β ^ m) ((E).orthogonalProjectionOnto u) =
      (E).orthogonalProjectionOnto (timeTranslate β ((2*m : ℕ) : ℤ) u) := by
  let k : ℤ := ↑(2*m : ℕ)
  rw [level]
  apply ext_inner_right ℂ
  intro y
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  have hshift (w : Lp ℂ 2 μ) :
      inner ℂ (timeTranslate β k w) y.val = inner ℂ w (timeTranslate β (-k) y.val) := by
    have h := (timeTranslate β k).inner_map_map w (timeTranslate β (-k) y.val)
    rwa [timeTranslate_add,add_neg_cancel,timeTranslate_zero] at h
  let v := timeTranslate β (-k) y.val
  have hv : v ∈ lpMeas ℂ ℂ pastInfo 2 μ := timeTranslate_mem β _ y fun j hj => by
    change ((Pi.single 0 (-k) : Site) + j) 0 ≤ 0
    simp [show j 0 = 0 from hj,k]
  let : Fact (pastInfo ≤ inferInstanceAs (MeasurableSpace Config)) := ⟨observed_le 2 (lower 0 0)⟩
  let Q := lpMeas ℂ ℂ pastInfo 2 μ
  have hp : Q.starProjection u = (E).starProjection u := lower_projection β hu
  change inner ℂ (timeTranslate β k ((E).starProjection u)) y.val =
    inner ℂ (timeTranslate β k u) y.val
  rw [hshift,hshift,← hp,Submodule.inner_starProjection_left_eq_right,
    Q.starProjection_eq_self_iff.mpr hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
