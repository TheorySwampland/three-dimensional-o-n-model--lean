module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Play
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Markov
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Bound.Conditional

/-! The two projected endpoints of a lattice sandwich can be replaced by
their future readings, with the bra reflected across the first plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open MeasureTheory StatisticalMechanics NonGaussian CenterPlane
open Stiffness.Markov (lower upper)
open Planar.Recovery.Plane (face_le)
open Planar.Recovery.Plane.Sheet.Mirror (reflection reflection_read mean_reflection)
open Planar.Recovery.Plane.Sheet.Mirror.Time (Bounded observe readLp readLp_ae readLp_inner
  project cross_inner bounded_memLp)
open Axis.Purity.Insert (Plays lift)
open Equator.Loop.Time.Light.Plane (Whole)
open Equator.Plane.Bridge (Config)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {F G : Config → ℂ}

include hν

private theorem observe_reflect (hF : Measurable F) (bF : Bounded F)
    (hm : Measurable (F ∘ reflection 0 0)) :
    observe ν F hF bF = observe ν (F ∘ reflection 0 0) hm (bF.comp _) := by
  have h := bounded_memLp ν hF bF
  have h' := bounded_memLp ν hm (bF.comp _)
  refine Subtype.ext (Lp.ext ?_)
  exact (h.condExpL2_ae_eq_condExp (𝕜 := ℂ) face_le).trans
    ((mean_reflection hν (j := 0) (m := 0) (h.integrable one_le_two)).symm.trans
      (h'.condExpL2_ae_eq_condExp (𝕜 := ℂ) face_le).symm)

private theorem future_inner (hF : Measurable[observed 2 (upper 0 0)] F)
    (hG : Measurable[observed 2 (upper 0 0)] G) (bF : Bounded F) (bG : Bounded G) :
    ⟪observe ν F (hF.mono (observed_le 2 _) le_rfl) bF,
      observe ν G (hG.mono (observed_le 2 _) le_rfl) bG⟫_ℂ =
      ∫ σ, star (F (reflection 0 0 σ)) * G σ ∂ν.toMeasure := by
  have hR : Measurable[observed 2 (lower 0 0)] (F ∘ reflection 0 0) :=
    reflection_read (j := 0) (m := 0) (b := false) hF
  let u := readLp ν _ hR (bF.comp _)
  let v := readLp ν _ hG bG
  have hu : u ∈ lpMeas ℂ ℂ (observed 2 (lower 0 0)) 2 ν.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_, hR.stronglyMeasurable, readLp_ae ν _ hR _⟩
  have hv : v ∈ lpMeas ℂ ℂ (observed 2 (upper 0 0)) 2 ν.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_, hG.stronglyMeasurable, readLp_ae ν _ hG _⟩
  rw [observe_reflect hν _ bF (hR.mono (observed_le 2 _) le_rfl)]
  calc
    _ = ⟪u, (project v).val⟫_ℂ := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ _
    _ = ⟪u, v⟫_ℂ := (cross_inner hν hu hv).symm
    _ = _ := readLp_inner ν _ _ hR hG _ _

theorem plays_inner {S : Whole ν →L[ℂ] Whole ν} {Z : Config → ℂ} {n : ℕ}
    (h : Plays S n Z) (hF : Measurable[observed 2 (upper 0 0)] F)
    (hG : Measurable[observed 2 (upper 0 0)] G) (bF : Bounded F) (bG : Bounded G) :
    ⟪observe ν F (hF.mono (observed_le 2 _) le_rfl) bF,
      S (observe ν G (hG.mono (observed_le 2 _) le_rfl) bG)⟫_ℂ =
      ∫ σ, star (F (reflection 0 0 σ)) * (Z σ * G (shift (lift n) σ)) ∂ν.toMeasure := by
  have hm := (h.later hG).mono (observed_le 2 _) le_rfl
  rw [h.act _ hG _ bG hm (h.later_bounded bG)]
  exact future_inner hν hF (h.later hG) bF (h.later_bounded bG)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
