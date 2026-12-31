module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Definition
public import MaximalCorrelation.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Ball
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! The single plane and the exterior of the open ball use the same
integer radius. The reflected reading can touch the plane, since all
sites of the ball are strictly below it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection

open MeasureTheory Synchronous
open Determinant (predict predict_depends)
open QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal.Bond (ball)
open Planar.Scaling.Thermal.Exclusion.Wall.Response (ball_inside)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open scoped InnerProductSpace

variable {ν : State} {β : ℝ} {X Y : Reading} {h : ℕ}

private abbrev axis := Normal.axis 2

private def flip (h : ℕ) (X : Reading) : Reading :=
  X.comp ⟨fun σ => σ ∘ axis.mirror (2*h),continuous_pi fun _ => continuous_apply _⟩

private theorem reflected_outside (hp : 0 < h) (hX : DependsOn X (box h : Set Site)) :
    DependsOn (flip h X) (ball h : Set Site)ᶜ := by
  intro σ τ hst
  apply hX
  intro x hx
  apply hst
  intro hmem
  have h₁ := ((PhaseDiagram.Pressure.box_mem_iff _ _).mp hx 2).2
  have h₂ := ((PhaseDiagram.Pressure.box_mem_iff _ _).mp (ball_inside hp hmem) 2).2
  rw [axis,Normal.axis_mirror] at h₂
  simp only [QFTInfra.LatticeMaximalCorrelation.axisReflection,Function.update_self] at h₂
  omega

private theorem flip_mean (hr : IsReflectionPositiveState ν.toMeasure) (h : ℕ) (X : Reading) :
    E ν (flip h X) = E ν X := by
  have hm := axis.mirror_preserving hr (2*h)
  have hi := integral_map hm.aemeasurable X.continuous.aestronglyMeasurable
  rw [hm.map_eq] at hi
  exact hi.symm

private theorem flip_pair (hr : IsReflectionPositiveState ν.toMeasure) (h : ℕ) (X Y : Reading) :
    E ν (X * flip h Y) = E ν (Y * flip h X) := by
  rw [← flip_mean hr h (Y * flip h X)]
  congr 1
  ext σ
  have hi : (σ ∘ axis.mirror (2*h)) ∘ axis.mirror (2*h) = σ :=
    funext fun x => congrArg σ (axis.mirror_involutive _ x)
  simp only [flip,ContinuousMap.mul_apply,ContinuousMap.comp_apply,ContinuousMap.coe_mk,hi]
  exact mul_comm _ _

private theorem flip_norm (hr : IsReflectionPositiveState ν.toMeasure) (h : ℕ) (X : Reading) :
    ‖vec ν (flip h X)‖ = ‖vec ν X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_vec, inner_vec]
  exact flip_mean hr h (X*X)

theorem ball_neighborhood (hp : 0 < h) : neighborhood (ball h) ⊆ box h := by
  have ht := ball_inside hp
  have hs : neighborhood (ball h) ⊆ neighborhood (box (h-1)) :=
    Finset.union_subset_union ht (Finset.union_subset_union
      (Finset.image_mono _ (incident_mono ht)) (Finset.image_mono _ (incident_mono ht)))
  simpa only [Nat.sub_add_cancel hp] using hs.trans (Critical.Activation.neighborhood_box (h-1))

theorem mirror_le (hg : IsGibbsState β ν) (hr : IsReflectionPositiveState ν.toMeasure)
    (hp : 0 < h) (hX : DependsOn X (box h : Set Site)) :
    Planar.Stress.Fixed.Shell.mirror ν X h ≤ D ν X h := by
  let Z := predict β (ball h) X
  have hz : DependsOn Z (box h : Set Site) := predict_depends hX (ball_neighborhood hp)
  have hd : D ν X h = ‖vec ν Z‖ := congrArg norm (P_vec hg h X)
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _,?_⟩
  have he : axis.mirror (2*h) =
      QFTInfra.Lattice.MaximalCorrelation.axisReflection 2 (2*h) :=
    (Normal.axis_mirror 2 _).trans rfl
  rw [← he]
  change E ν (X * flip h X) ≤ _
  rw [← mul_predict hg _ _ (reflected_outside hp hX),flip_pair hr]
  refine (le_abs_self _).trans ((E_le ν X (flip h Z) (reflected_outside hp hz)).trans_eq ?_)
  rw [flip_norm hr,hd,sq]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection
end
