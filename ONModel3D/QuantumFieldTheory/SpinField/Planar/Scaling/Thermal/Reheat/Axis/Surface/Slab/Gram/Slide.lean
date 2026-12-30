module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Markov

/-! Spatial translation preserves both the time face and the future of a heated row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab.Gram

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Stiffness.Markov (level lower upper reindex mirror mirror_apply)
open CenterPlane
open Recovery.Plane (face face_le)
open Reheat.Axis.Surface.Plane (Whole shift_preserves)

local notation "pastInfo" => observed 2 (lower 0 0)
local notation "nextInfo" => observed 2 (upper 0 0)
variable (β : Band)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)
local notation "E" => lpMeas ℂ ℂ face 2 μ
local notation "V" => lpMeas ℂ ℂ nextInfo 2 μ

def slide (z : Site) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (shift_preserves β z)

theorem slide_ae (z : Site) (x : Lp ℂ 2 μ) : ⇑(slide β z x) =ᵐ[μ] x ∘ shift z :=
  Lp.coeFn_compMeasurePreserving _ _

private theorem slide_mem {z : Site} {A : Set Site}
    (hz : ∀ j ∈ A, z + j ∈ A) {x : Lp ℂ 2 μ}
    (hx : x ∈ lpMeas ℂ ℂ (observed 2 A) 2 μ) :
    slide β z x ∈ lpMeas ℂ ℂ (observed 2 A) 2 μ := by
  obtain ⟨g,hg,h⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hx
  have hp := shift_preserves β z
  have hm : Measurable[observed 2 A] (g ∘ shift z) := by
    apply measurable_observed ((hg.measurable.mono (observed_le 2 A) le_rfl).comp hp.measurable)
    intro σ τ hστ
    exact dependsOn_of_observed hg.measurable fun j hj => hστ _ (hz j hj)
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,hm.stronglyMeasurable,
    (slide_ae β z x).trans (hp.quasiMeasurePreserving.ae_eq_comp h)⟩

theorem slide_future {z : Site} (hz : z 0 = 0) {x : Lp ℂ 2 μ} (hx : x ∈ V) :
    slide β z x ∈ V := by
  refine slide_mem β (A := upper 0 0) (fun j hj => ?_) hx
  change 0 ≤ (z+j) 0
  simpa only [Pi.add_apply,hz,zero_add] using (show 0 ≤ j 0 from hj)

private theorem slide_inverse (z : Site) (x : Lp ℂ 2 μ) : slide β z (slide β (-z) x) = x := by
  apply Lp.ext
  refine (slide_ae β z _).trans
    (((shift_preserves β z).quasiMeasurePreserving.ae_eq_comp (slide_ae β (-z) x)).trans ?_)
  refine .of_forall fun σ => congrArg x ?_
  funext i
  simp [shift,← add_assoc]

theorem remove_right {z : Site} (hz : z 0 = 0) (x : Whole β) (v : Lp ℂ 2 μ) :
    inner ℂ x.val (slide β z ((E).starProjection v)) = inner ℂ x.val (slide β z v) := by
  have hm : slide β (-z) x.val ∈ E := by
    refine slide_mem β (A := level 0 0) (fun j hj => ?_) x.property
    change (-z+j) 0 = 0
    simp [hz,show j 0 = 0 from hj]
  have hs (u : Lp ℂ 2 μ) : inner ℂ x.val (slide β z u) = inner ℂ (slide β (-z) x.val) u := by
    have he := (slide β z).inner_map_map (slide β (-z) x.val) u
    rwa [slide_inverse] at he
  rw [hs,hs,← Submodule.inner_starProjection_left_eq_right,
    (E).starProjection_eq_self_iff.mpr hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab.Gram
end
