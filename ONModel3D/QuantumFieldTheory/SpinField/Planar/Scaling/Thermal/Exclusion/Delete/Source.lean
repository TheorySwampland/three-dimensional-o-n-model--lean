module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source.Preparation

/-! Supply the wall comparison of a low-charge trial either from
scalar cut expectations or from local one-wall predictions. The
bounds may depend on the fixed geometry of the trial. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

open Filter
open Wall (Geometry)

variable {B K n : ℕ} {d C D : ℝ} {p : Wall.Pair}

theorem Cover.increase (h : Cover p B K n d C) (hle : C ≤ D) :
    Cover p B K n d D where
  near := h.near.mono fun σ hσ => hσ.trans
    (mul_le_mul_of_nonneg_right hle (Cover.inner_nonneg p B K n σ))
  far := h.far.mono fun σ hσ => hσ.trans
    (mul_le_mul_of_nonneg_right hle (Cover.outer_nonneg p B n σ))

namespace Source

variable {ι : Type*} {l : Filter ι} {u : ι → ℕ} {P : ι → Wall.Pair}

/-- Two scalar moments, with one cut at each end. -/
theorem cover_of_bound (ht : Current.BoundedTwist) (hu : Tendsto u l atTop)
    (hg : ∀ᶠ i in l, Geometry (P i) B K (u i))
    (hb : ∃ M, ∀ᶠ i in l, Bound (P i) B K (u i) d M) :
    ∃ C : ℝ, ∀ c > C, ∀ᶠ i in l, Cover (P i) B K (u i) d c := by
  obtain ⟨M,hM⟩ := hb
  obtain ⟨A,_,hA⟩ := eventual ht M
  have h := hA l u P (d := d) hu hg (fun m hm => hM.mono fun _ h =>
    ⟨h.near,h.far,h.inside.trans hm.le,h.outside.trans hm.le⟩)
  exact ⟨A,fun _ hc => h.mono fun _ hi => hi.increase hc.le⟩

/-- Only free predictions of local sources are required when the
far source is a distant translation. The centers and radii are allowed
to vary along the preparation filter. -/
theorem cover_of_prepared (ht : Current.BoundedTwist)
    (hg : ∀ᶠ i in l, Geometry (P i) B K (u i))
    (hp : ∃ M, ∀ᶠ i in l, Prepared (P i) B K (u i) d M) :
    ∃ C : ℝ, ∀ c > C, ∀ᶠ i in l, Cover (P i) B K (u i) d c := by
  obtain ⟨M,hM⟩ := hp
  obtain ⟨A,_,hA⟩ := of_prepared ht
  refine ⟨A * M,fun _ hc => ?_⟩
  filter_upwards [hg,hM] with i hi hm
  exact (hA hi hm).increase hc.le

end Source
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete
