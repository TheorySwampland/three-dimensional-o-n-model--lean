module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Fibre

/-! The wired endpoint cover estimate of `lee/series.md` (2).
Splitting the axial field before taking the pinned limit avoids the
two conversions to and from angular curvature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch

open NonGaussian

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype J]

/-- Subadditivity of the wired two-point reading over a finite cover.
The first endpoint stays wired throughout. -/
theorem split_one (g : Bridge.Graph V E) (A B : Finset V) (F : J → Finset V)
    (hF : ∀ i, F i ⊆ B) (hc : ∀ x ∈ B, ∃ i, x ∈ F i) :
    τ g A B ≤ ∑ i, τ g A (F i) := by
  simp_rw [tau_eq_fixed]
  refine fixed_split (identify g (oneRoot A)) none (B.image some)
    (fun i => (F i).image some) (fun i => Finset.image_mono some (hF i)) ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨i, hi⟩ := hc x hx
  exact ⟨i, Finset.mem_image_of_mem some hi⟩

/-- The constant-eight form used by the wired mass certificate. -/
theorem split (g : Bridge.Graph V E) (A B : Finset V) (F : J → Finset V)
    (_hd : Disjoint A B) (hF : ∀ i, F i ⊆ B) (hc : ∀ x ∈ B, ∃ i, x ∈ F i) :
    τ g A B ≤ 8 * ∑ i, τ g A (F i) :=
  (split_one g A B F hF hc).trans <| le_mul_of_one_le_left
    (Finset.sum_nonneg fun _ _ => nonneg _ _ _) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch
