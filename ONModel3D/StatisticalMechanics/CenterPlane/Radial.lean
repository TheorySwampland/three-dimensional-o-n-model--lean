module

public import ONModel3D.StatisticalMechanics.CenterPlane.Vector
public import ONModel3D.StatisticalMechanics.CenterPlane.PinOrder
public import ONModel3D.StatisticalMechanics.CenterPlane.Front
import ONModel3D.StatisticalMechanics.CenterPlane.Rigidity
import ONModel3D.StatisticalMechanics.CenterPlane.Tangent
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! The one-site normal comparison at a fixed finite pattern,
center-plane/diamond.md, lines 38–50 and 70–73. Both readings use the
same unnormalized window density. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {D : Finset Site} {k : Fin 3} {x : Site} {v : Pattern N D}

theorem pin_normalWeight (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N))
    (k : Fin 3) (hx : x ∈ D) (v : Pattern N D) (u : Rot N) :
    pin β μ D (normalWeight β k x u) v =
      pin β μ D (siteRead N (x + Pi.single k 1)
        (kernel β (v ⟨x, hx⟩) (rotateSpin u (v ⟨x, hx⟩)).val)) v := by
  refine pin_congr β μ D v fun σ => ?_
  have he : fillRegion D σ v x = v ⟨x, hx⟩ := by simp [fillRegion, hx]
  rw [normalWeight_apply, siteRead_apply, kernel_apply, he]

private theorem gap_pin_eq (β : ℝ) (μ ν : ProbabilityMeasure (SpinConfiguration N))
    (k : Fin 3) (hx : x ∈ D) (v : Pattern N D) (u : Rot N) :
    gap ((pinCLM β ν D v - pinCLM β μ D v).comp (siteRead N (x + Pi.single k 1)))
      β (v ⟨x, hx⟩) (rotateSpin u (v ⟨x, hx⟩)).val =
      pin β ν D (normalWeight β k x u) v - pin β μ D (normalWeight β k x u) v := by
  rw [pin_normalWeight β ν k hx, pin_normalWeight β μ k hx]
  rfl

private theorem gap_pin_bounds (hg : IsGibbsState β μ) (hs : IsGibbsState β ν)
    (ha : AgreesOn μ.toMeasure ν.toMeasure (D : Set Site)) (hx : x ∈ D)
    (h : ∀ u : Rot N, pin β μ D (normalWeight β k x u) v ≤
      pin β ν D (normalWeight β k x u) v) :
    let L := (pinCLM β ν D v - pinCLM β μ D v).comp (siteRead N (x + Pi.single k 1))
    L 1 = 0 ∧ ∀ w : Spin N, 0 ≤ gap L β (v ⟨x, hx⟩) w.val := by
  constructor
  · change pin β ν D 1 v - pin β μ D 1 v = 0
    rw [pin_eq_of_agreesOn hg hs ha 1 (fun _ _ _ => rfl), sub_self]
  · intro w
    let s := v ⟨x, hx⟩
    let R := (ℝ ∙ (s.val - w.val))ᗮ.reflection
    have he : rotateSpin R s = w := Subtype.ext
      (Submodule.reflection_sub ((norm_eq_of_mem_sphere s).trans (norm_eq_of_mem_sphere w).symm))
    rw [← he, gap_pin_eq β μ ν k hx v R]
    exact sub_nonneg.mpr (h R)

theorem vector_mem_span_of_pin_le (hg : IsGibbsState β μ) (hs : IsGibbsState β ν)
    (ha : AgreesOn μ.toMeasure ν.toMeasure (D : Set Site)) (hβ : 0 < β) (hx : x ∈ D)
    (h : ∀ u : Rot N, pin β μ D (normalWeight β k x u) v ≤
      pin β ν D (normalWeight β k x u) v) :
    vector (pinCLM β ν D v - pinCLM β μ D v) (x + Pi.single k 1) ∈ ℝ ∙ (v ⟨x, hx⟩).val := by
  obtain ⟨h1, hgap⟩ := gap_pin_bounds hg hs ha hx h
  apply tangent_mem_span
  intro u hu
  rw [inner_vector]
  exact (gap_radial hβ h1 hgap u).trans (by rw [hu, zero_mul])

theorem pin_eq_of_vector_zero (hg : IsGibbsState β μ) (hs : IsGibbsState β ν)
    (ha : AgreesOn μ.toMeasure ν.toMeasure (D : Set Site)) (hβ : 0 < β) (hx : x ∈ D)
    (h : ∀ u : Rot N, pin β μ D (normalWeight β k x u) v ≤
      pin β ν D (normalWeight β k x u) v)
    (hz : vector (pinCLM β ν D v - pinCLM β μ D v) (x + Pi.single k 1) = 0)
    (u : Rot N) :
    pin β μ D (normalWeight β k x u) v = pin β ν D (normalWeight β k x u) v := by
  obtain ⟨h1, hgap⟩ := gap_pin_bounds hg hs ha hx h
  have he := gap_rigidity hβ h1 hgap (by
    rw [ContinuousLinearMap.comp_apply, siteRead_probe, ← inner_vector, hz, inner_zero_right])
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← gap_pin_eq β μ ν k hx v u, gap, he]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
