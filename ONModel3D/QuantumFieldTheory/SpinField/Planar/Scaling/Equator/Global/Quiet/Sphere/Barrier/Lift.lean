module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Log
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Local.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Exterior

/-! Pressure on an annulus is unchanged by adjoining independent spins. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open NonGaussian MeasureTheory
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap Stress.Fixed.Gap.Screen

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {K k : ℝ}
  {R : ℕ} {Ω : Finset Site} {w : Site → ℝ}

private def volumeEmbedding {Λ Ω : Finset Site} (h : Λ ⊆ Ω) : ↥Λ ↪ ↥Ω :=
  ⟨fun x => ⟨x.val,h x.property⟩, fun _ _ he => Subtype.ext (congrArg (fun y : ↥Ω => y.val) he)⟩

private theorem map_region {Λ Ω D : Finset Site} (h : Λ ⊆ Ω) (hD : D ⊆ Λ) :
    (region Λ D).map (volumeEmbedding h) = region Ω D := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    have hj' : j.val ∈ D := mem_region.mp hj
    exact mem_region.mpr hj'
  · intro hi
    have hi' := mem_region.mp hi
    exact Finset.mem_map.mpr ⟨⟨i.val,hD hi'⟩,mem_region.mpr hi',Subtype.ext rfl⟩

private theorem induced_restrict {Λ D : Finset Site} (h : Λ ⊆ Ω) (hD : D ⊆ Λ) (β : ℝ)
    (o' : ↥Ω) (o : ↥Λ) (z : ↥Ω → Circle) :
    induced β o' D z = induced β o D (z ∘ volumeEmbedding h) := by
  obtain ⟨η,rfl⟩ := (XY.points ↥Ω).surjective z
  have hp : (XY.points ↥Ω η) ∘ volumeEmbedding h =
      XY.points ↥Λ (Finset.restrict₂ (π := fun _ => Spin 2) h η) := rfl
  rw [hp, induced_weight β o' (hD.trans h), induced_weight β o hD]
  rfl

private theorem field_restrict {Λ : Finset Site} (h : Λ ⊆ Ω)
    (hw : ∀ x ∉ Λ, w x = 0) (z : ↥Ω → Circle) :
    Pressure.field (Ω := Ω) w z = Pressure.field (Ω := Λ) w (z ∘ volumeEmbedding h) := by
  let F (i : ↥Ω) := w i.val * XY.re (z i)
  have hm : (∑ i : ↥Λ, F (volumeEmbedding h i)) =
      ∑ i ∈ (Finset.univ : Finset ↥Λ).map (volumeEmbedding h), F i := by
    rw [Finset.sum_map]
  have hs : (∑ i ∈ (Finset.univ : Finset ↥Λ).map (volumeEmbedding h), F i) =
      ∑ i : ↥Ω, F i := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have hi' : i.val ∉ Λ := fun hv =>
      hi (Finset.mem_map.mpr ⟨⟨i.val,hv⟩,Finset.mem_univ _,Subtype.ext rfl⟩)
    simp [F, hw _ hi']
  exact congrArg Real.exp (hm.trans hs).symm

theorem lift (hR : 0 < R) (hΩ : Pressure.volume R ⊆ Ω) (hw : Pressure.Profile ν K R w)
    (hp : ∀ o : ↥(Pressure.volume R), Pressure.Aligned (Pressure.source o w)
      (region (Pressure.volume R) (Pressure.inner R))
      (region (Pressure.volume R) (Pressure.seam R)) k)
    (o' : ↥Ω) :
    Pressure.Aligned (induced betaChi o' (Pressure.left R) * Pressure.field (Ω := Ω) w)
      (region Ω (Pressure.inner R)) (region Ω (Pressure.seam R)) k := by
  let o := Classical.choice (Pressure.volume_nonempty hR)
  have hseam : Pressure.seam R ⊆ Pressure.volume R := by
    intro x hx
    exact Finset.mem_sdiff.mpr
      ⟨Critical.Cut.box_subset (by omega : 8*R ≤ 128*R) (Finset.mem_sdiff.mp hx).1,
        Angle.wall_disjoint_of_lt (by omega : R/8 < 8*R) x hx⟩
  have hs : ∀ x ∉ Pressure.volume R, w x = 0 := fun x hx =>
    hw.2.1 x (fun hy => hx (Pressure.left_subset R (Pressure.middle_subset R hy)))
  have he : induced betaChi o' (Pressure.left R) * Pressure.field (Ω := Ω) w =
      fun z => Pressure.source o w (z ∘ volumeEmbedding hΩ) := by
    funext z
    change induced betaChi o' (Pressure.left R) z * Pressure.field w z =
      induced betaChi o (Pressure.left R) (z ∘ volumeEmbedding hΩ) *
        Pressure.field w (z ∘ volumeEmbedding hΩ)
    rw [induced_restrict hΩ (Pressure.left_subset R) betaChi o' o, field_restrict hΩ hs]
  rw [he, ← map_region hΩ (Pressure.inner_subset R), ← map_region hΩ hseam]
  unfold Pressure.Aligned
  rw [← Finset.map_union, Period.Local.integral_restrict]
  simp only [Period.Local.pinned_restrict]
  exact hp o

theorem lift_ferro (hw : Pressure.Profile ν K R w) (o' : ↥Ω) :
    Pressure.Ferro (induced betaChi o' (Pressure.left R) * Pressure.field (Ω := Ω) w) :=
  (Pressure.Ferro.graph _ _ (XY.freeCoupling_nonneg betaChi_pos.le _ _)).mul
    (Pressure.field_ferro hw.1)

theorem lift_support (hΩ : Pressure.volume R ⊆ Ω) (hw : Pressure.Profile ν K R w) (o' : ↥Ω) :
    Pressure.Supported (region Ω (Pressure.left R))
      (induced betaChi o' (Pressure.left R) * Pressure.field (Ω := Ω) w) := by
  intro z v h
  refine congrArg₂ (· * ·)
    (induced_depends betaChi o' ((Pressure.left_subset R).trans hΩ) z v h)
    (congrArg Real.exp (Finset.sum_congr rfl fun i _ => ?_))
  by_cases hm : i.val ∈ Pressure.middle R
  · rw [h i (mem_region.mpr (Pressure.middle_subset R hm))]
  · rw [hw.2.1 i.val hm, zero_mul, zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
end
