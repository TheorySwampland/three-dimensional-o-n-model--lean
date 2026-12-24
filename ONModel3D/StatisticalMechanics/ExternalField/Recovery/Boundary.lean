module

public import ONModel3D.StatisticalMechanics.ExternalField.Recovery.Update
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Boundary
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
public import ONModel3D.StatisticalMechanics.FiniteDLR

/-! The field factor of a cube depends on the exterior and on the
direction of the field only through a surface factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery

open Filter MeasureTheory PhaseDiagram
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β h : ℝ} {e u : Spin N} {Λ : Finset Site}

theorem update_window (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :
    ResamplesWindow β Λ (updateLaw β Λ σ) := by
  intro F
  let G : C(SpinConfiguration N,ℝ) := ⟨_,continuous_resample β Λ (observe F)⟩
  exact (integral_updateLaw _ _ _ _).trans
    ((integral_resample_of_subset β (Finset.Subset.refl Λ) σ (observe F)).trans
      (integral_updateLaw β Λ σ G).symm)

theorem tilt_depends (e : Spin N) (h : ℝ) (Λ : Finset Site) :
    DependsOn (tilt e h Λ) (Λ : Set Site) := by
  intro σ τ he
  exact congrArg (fun z => Real.exp (h * z))
    (Finset.sum_congr rfl fun x hx => by rw [he x hx])

/-- The surface cost of changing the exterior of a cube. -/
def surfaceCost (β : ℝ) (r : ℕ) : ℝ := 248 * |β| * ((box (r+1) \ box r).card : ℝ)

theorem resample_tilt_le (β : ℝ) (e : Spin N) (h : ℝ) (r : ℕ) (σ τ : SpinConfiguration N) :
    resample β (box (r+1)) (tilt e h (box (r+1))) σ ≤ Real.exp (surfaceCost β r) *
      resample β (box (r+1)) (tilt e h (box (r+1))) τ := by
  rw [← integral_updateLaw,← integral_updateLaw]
  exact Infrared.integral_le_of_resamplesWindow r (update_window β _ σ) (update_window β _ τ)
    (tilt e h _).continuous (fun ρ => (tilt_pos e h _ ρ).le) (tilt_depends e h _)

/-- Any two directions are exchanged by an internal reflection. -/
theorem exists_rotation (e u : Spin N) :
    ∃ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, rotatePoint U e = u := by
  refine ⟨(ℝ ∙ (e.val - u.val))ᗮ.reflection,Subtype.ext ?_⟩
  exact Submodule.reflection_sub ((norm_eq_of_mem_sphere e).trans (norm_eq_of_mem_sphere u).symm)

theorem tilt_rotate (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (e : Spin N) (h : ℝ)
    (Λ : Finset Site) (σ : SpinConfiguration N) :
    tilt (rotatePoint U e) h Λ (rotateConfig U σ) = tilt e h Λ σ := by
  refine congrArg (fun z => Real.exp (h * z)) (Finset.sum_congr rfl fun x _ => ?_)
  exact U.inner_map_map e.val (σ x).val

theorem resample_tilt_direction (β : ℝ) (e u : Spin N) (h : ℝ) (r : ℕ)
    (σ : SpinConfiguration N) :
    resample β (box (r+1)) (tilt u h (box (r+1))) σ ≤ Real.exp (surfaceCost β r) *
      resample β (box (r+1)) (tilt e h (box (r+1))) σ := by
  obtain ⟨U,rfl⟩ := exists_rotation e u
  refine (resample_tilt_le β _ h r σ (rotateConfig U σ)).trans_eq ?_
  rw [rotate_resample]
  exact congrArg (fun F => Real.exp (surfaceCost β r) * resample β (box (r+1)) F σ)
    (ContinuousMap.ext fun τ => tilt_rotate U e h _ τ)

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
end
