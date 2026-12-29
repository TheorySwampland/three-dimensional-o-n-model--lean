module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Block

/-! A transverse lattice shift moves a time block by unitary conjugation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (lower upper)
open Recovery.Plane
open Recovery.Plane.Sheet.Mirror.Time (Block Bounded project readLp readLp_ae)
open Light.Plane (Whole)
open scoped InnerProductSpace ComplexConjugate

local notation "Config" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}

private theorem shift_comp (v w : Site) (σ : Config) :
    shift w (shift v σ) = shift (v+w) σ := by
  funext x
  change σ (v+(w+x)) = σ (v+w+x)
  rw [add_assoc]

private theorem observed_shift {A : Set Site} {U : Config → ℂ} (v : Site)
    (hA : ∀ x ∈ A, v+x ∈ A) (hU : Measurable[observed 2 A] U) :
    Measurable[observed 2 A] (U ∘ shift v) := by
  apply measurable_observed ((hU.mono (observed_le 2 _) le_rfl).comp (continuous_shift _).measurable)
  intro σ τ hστ
  exact dependsOn_of_observed hU (fun x hx => hστ _ (hA x hx))

private theorem project_move {A : Set Site} {U : Config → ℂ} (v : Site) (hv : v 0 = 0)
    (h : Measurable[observed 2 A] U) (hb : Bounded U)
    (h' : Measurable[observed 2 A] (U ∘ shift v)) :
    project (readLp ν (U ∘ shift v) h' (hb.comp _)) = Cone.spatial hν v hv (project (readLp ν U h hb)) := by
  have hLp : readLp ν (U ∘ shift v) h' (hb.comp _) = Cone.bulkTranslate hν v (readLp ν U h hb) := by
    apply Lp.ext
    exact (readLp_ae ν _ h' (hb.comp _)).trans
      (((Cone.bulkTranslate_ae hν v _).trans
        ((Thermal.Bond.shift_preserves hν v).quasiMeasurePreserving.ae_eq_comp (readLp_ae ν U h hb))).symm)
  rw [hLp]
  exact (Cone.spatial_project hν v hv _).symm

theorem block_move {P : Whole ν →L[ℂ] Whole ν} (a : Block hν P) (v : Site) (hv : v 0 = 0) :
    ∃ b : Block hν (Cone.spatial hν v hv * P * Cone.spatial hν (-v) (by simp [hv])),
      b.value = a.value ∘ shift v := by
  have hneg : (-v) 0 = 0 := by simp [hv]
  have hs (w : Site) (hw : w 0 = 0) (x : Site) : (w+x) 0 = x 0 := by simp [hw]
  have hblock : Measurable[observed 2 (upper 0 0 ∩ lower 0 1)] (a.value ∘ shift v) :=
    observed_shift v (fun x hx => by
      change (0 ≤ (v+x) 0) ∧ (v+x) 0 ≤ 1
      rw [hs v hv]
      exact hx) a.measurable
  refine ⟨⟨a.value ∘ shift v, hblock, a.bounded.comp _, ?_⟩, rfl⟩
  intro U V hU hV bU bV
  let U' := U ∘ shift (-v)
  let V' := V ∘ shift (-v)
  have hU' : Measurable[observed 2 (lower 0 0)] U' :=
    observed_shift (-v) (fun x hx => by
      change (-v+x) 0 ≤ 0
      rwa [hs (-v) hneg]) hU
  have hV' : Measurable[observed 2 (upper 0 1)] V' :=
    observed_shift (-v) (fun x hx => by
      change 1 ≤ (-v+x) 0
      rwa [hs (-v) hneg]) hV
  let H (σ : Config) := star (U' σ) * a.value σ * V' σ
  have hH : Measurable H := by
    change Measurable (fun σ => conj (U' σ) * a.value σ * V' σ)
    exact ((Complex.continuous_conj.measurable.comp (hU'.mono (observed_le 2 _) le_rfl)).mul
      (a.measurable.mono (observed_le 2 _) le_rfl)).mul (hV'.mono (observed_le 2 _) le_rfl)
  have hp := Thermal.Bond.shift_preserves hν v
  have hm := integral_map (μ := ν.toMeasure) hp.measurable.aemeasurable hH.aestronglyMeasurable
  rw [hp.map_eq] at hm
  calc
    _ = ∫ σ, H (shift v σ) ∂ν.toMeasure := by
      apply integral_congr_ae (.of_forall fun σ => ?_)
      simp only [H, U', V', Function.comp_apply, shift_comp, add_neg_cancel]
      have hz : shift (0 : Site) σ = σ := by funext i; simp [shift]
      rw [hz]
    _ = ∫ σ, H σ ∂ν.toMeasure := hm.symm
    _ = inner ℂ (project (readLp ν U' hU' (bU.comp _))) (P (project (readLp ν V' hV' (bV.comp _)))) :=
      a.inserts U' V' hU' hV' (bU.comp _) (bV.comp _)
    _ = _ := by
      rw [project_move (hν := hν) (-v) hneg hU bU hU',
        project_move (hν := hν) (-v) hneg hV bV hV', Cone.spatial_inner hν (-v) hneg]
      simp only [neg_neg, mul_apply_eq_comp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end
