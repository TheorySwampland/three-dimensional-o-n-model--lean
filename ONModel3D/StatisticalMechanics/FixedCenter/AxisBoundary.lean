module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Latitude
public import ONModel3D.StatisticalMechanics.PhaseDiagram.SignLimit

/-! Aligned finite-volume boundary conditions in os/vector/endpoint.md,
lines 77 and 88. The sign comparison gives the nonnegative axial mean
and the vanishing of the transverse means before any limit is taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

def aligned (β : ℝ) (i : Fin N) (Λ : Finset Site) : ProbabilityMeasure (SpinConfiguration N) :=
  updateLaw β Λ (fun _ => ⟨Length.pole i, mem_sphere_zero_iff_norm.mpr (Length.norm_pole i)⟩)

def Decreasing (β : ℝ) (i : Fin N) : Prop :=
  ∀ Λ Ω : Finset Site, neighborhood Λ ⊆ Ω → ∀ x ∈ Λ,
    magnetization (translate x (aligned β i Ω)) i ≤ magnetization (translate x (aligned β i Λ)) i

theorem translate_aligned (β : ℝ) (i : Fin N) (a : Site) (Λ : Finset Site) :
    translate a (aligned β i (move a Λ)) = aligned β i Λ := by
  apply readings_injective N
  funext F
  let b : Spin N := ⟨Length.pole i, mem_sphere_zero_iff_norm.mpr (Length.norm_pole i)⟩
  let G := F.comp ⟨_, continuous_shift a⟩
  rw [readings, readings, integral_translate a _ F.continuous]
  change (∫ τ, G τ ∂(updateLaw β (move a Λ) (fun _ => b)).toMeasure) =
    ∫ τ, F τ ∂(updateLaw β Λ (fun _ => b)).toMeasure
  rw [integral_updateLaw, integral_updateLaw]
  exact (resample_shift β a Λ F (fun _ => b)).symm

private theorem aligned_height_nonneg (hβ : 0 ≤ β) (Λ : Finset Site) (x : Site)
    (hx : x ∈ Λ) (u : Spin N) (hu : 0 ≤ u.val i) :
    0 ≤ ⟪u.val, magnetization (translate x (aligned β i Λ))⟫_ℝ := by
  let b : Spin N := ⟨Length.pole i, mem_sphere_zero_iff_norm.mpr (Length.norm_pole i)⟩
  have hb : 0 ≤ Sign.height u b := by
    change 0 ≤ ⟪u.val, Length.pole i⟫_ℝ
    rwa [real_inner_comm, Length.inner_pole]
  have hi : Sign.Increasing u (Sign.heightSum u {x}) := by
    intro η ξ _ he
    change (∑ k, Sign.height u (η k)) ≤ ∑ k, Sign.height u (ξ k)
    exact Finset.sum_le_sum fun k _ => he k
  have h := Sign.compare_increasing (σ := fun _ => b) hβ (fun _ => hb)
    (Finset.singleton_subset_iff.mpr hx) hi
  rw [Sign.readings_height_mirror, Sign.readings_heightSum,
    Finset.sum_coe_sort {x} (fun y =>
      ⟪u.val, magnetization (translate y (updateLaw β Λ (fun _ => b)))⟫_ℝ),
    Finset.sum_singleton] at h
  exact neg_le_self_iff.mp h

theorem aligned_nonneg (hβ : 0 ≤ β) (Λ : Finset Site) (x : Site) (hx : x ∈ Λ) :
    0 ≤ magnetization (translate x (aligned β i Λ)) i := by
  rw [← Length.inner_pole]
  exact aligned_height_nonneg hβ Λ x hx
    ⟨Length.pole i, mem_sphere_zero_iff_norm.mpr (Length.norm_pole i)⟩
    (by simp [Length.pole_apply])

theorem aligned_other (hβ : 0 ≤ β) (hij : i ≠ j) (Λ : Finset Site) (x : Site) (hx : x ∈ Λ) :
    magnetization (translate x (aligned β i Λ)) j = 0 := by
  let u : Spin N := ⟨Length.pole j, mem_sphere_zero_iff_norm.mpr (Length.norm_pole j)⟩
  let v : Spin N := ⟨-Length.pole j, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, Length.norm_pole])⟩
  have hu : 0 ≤ u.val i := by simp [u, Length.pole_apply, hij]
  have hv : 0 ≤ v.val i := by simp [v, Length.pole_apply, hij]
  have hl := aligned_height_nonneg hβ Λ x hx u hu
  have hr := aligned_height_nonneg hβ Λ x hx v hv
  simp only [u, v, inner_neg_left, Length.inner_pole, neg_nonneg] at hl hr
  exact le_antisymm hr hl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
end
end
