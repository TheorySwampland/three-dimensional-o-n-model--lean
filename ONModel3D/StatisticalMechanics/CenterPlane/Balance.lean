module

public import ONModel3D.StatisticalMechanics.CenterPlane.Neighbors
public import ONModel3D.StatisticalMechanics.CenterPlane.PinOrder
public import ONModel3D.StatisticalMechanics.CenterPlane.Tangent
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! The balance of the tangential neighbor readings in center-plane/diamond.md,
lines 75–79. Apply an inverse rotation to the window test before comparing
the two laws. The resulting density identity holds at every pattern. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {D : Finset Site} {x : Site}

theorem pin_changeWeight_eq (hg : IsGibbsState β μ) (hs : IsGibbsState β ν)
    (ha : AgreesOn μ.toMeasure ν.toMeasure (D : Set Site)) (B : Finset Site)
    (g : Site → Rot N) :
    pin β μ D (changeWeight β B g) = pin β ν D (changeWeight β B g) := by
  apply pin_eq_of_tests hg hs
  intro F
  let G : C(SpinConfiguration N, ℝ) :=
    (observe F).comp ⟨turn B (fun y => (g y).symm), continuous_turn _ _⟩
  have hd : DependsOn (⇑G) (D : Set Site) := by
    intro σ τ he
    apply congrArg F
    funext y
    change turn B (fun a => (g a).symm) σ y.val = turn B (fun a => (g a).symm) τ y.val
    simp only [turn, he y.val y.property]
  have hG (σ) : G (turn B g σ) = observe F σ := by
    simp only [G, ContinuousMap.comp_apply, ContinuousMap.coe_mk, turn_inverse]
  have he := ha G hd
  rw [integral_turn hg B g G, integral_turn hs B g G] at he
  simpa only [hG] using he

theorem pin_site_zero (hg : IsGibbsState β μ) (hs : IsGibbsState β ν)
    (ha : AgreesOn μ.toMeasure ν.toMeasure (D : Set Site)) (hx : x ∈ D)
    (v : Pattern N D) (u : SpinSpace N) :
    (pinCLM β ν D v - pinCLM β μ D v) (siteProbe N x u) = 0 := by
  have hd : DependsOn (⇑(siteProbe N x u)) (D : Set Site) := by
    intro σ τ he
    rw [siteProbe_apply, siteProbe_apply, he x hx]
  change pin β ν D (siteProbe N x u) v - pin β μ D (siteProbe N x u) v = 0
  rw [pin_eq_of_agreesOn hg hs ha _ hd, sub_self]

theorem neighbor_tangent (hg : IsGibbsState β μ) (hs : IsGibbsState β ν)
    (ha : AgreesOn μ.toMeasure ν.toMeasure (D : Set Site)) (hβ : 0 < β)
    (hx : x ∈ D) (v : Pattern N D) {u : SpinSpace N} (hu : ⟪(v ⟨x, hx⟩).val, u⟫_ℝ = 0) :
    (pinCLM β ν D v - pinCLM β μ D v) (neighborProbe N x u) = 0 := by
  refine tangent_zero hβ ?_ hu
  intro w
  let s := v ⟨x, hx⟩
  let R := (ℝ ∙ (s.val - w.val))ᗮ.reflection
  have hr : rotateSpin R s = w := Subtype.ext
    (Submodule.reflection_sub ((norm_eq_of_mem_sphere s).trans (norm_eq_of_mem_sphere w).symm))
  let G := NormedSpace.exp (β • neighborProbe N x (w.val - s.val))
  have he (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      pin β ρ D G v = pin β ρ D (changeWeight β {x} (fun _ => R)) v := by
    refine pin_congr β ρ D v fun σ => ?_
    have hf : fillRegion D σ v x = s := by simp [s, fillRegion, hx]
    rw [changeWeight_singleton, hf, hr]
  change pin β ν D G v - pin β μ D G v = 0
  rw [he ν, he μ, pin_changeWeight_eq hg hs ha, sub_self]

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
