module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Read
import Mathlib.Tactic.Linarith

/-! Monotonicity of a difference in one and the same finite pure layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Room

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Light (reading)
open Finset

variable {X A C B D G : Finset Sweep.Site} {S : Finset Sweep.Site → ℝ}

theorem reading_mono (hs : Submodular S) (hx : X ⊆ A) (hc : C ⊆ D) (hb : B ⊆ D)
    (hd : Disjoint A D) :
    reading S X C B ≤ reading S A C D := by
  have hm := hs.cmi_mono (B := ∅) (Finset.Subset.refl X) hb (hd.mono_left hx)
  have hn := hs.cmi_mono (B := C) hx (Finset.Subset.refl D) hd
  simp only [cmi,empty_union,union_empty,union_assoc,union_eq_right.mpr hc] at hm hn
  unfold reading
  linarith only [hm,hn]

/-- The smaller test and the bounded exterior may be chosen after
the placement. The lower rectangle is unchanged in both readings. -/
theorem reading_fee {n : ℕ}
    (ha : A ⊆ Plane.layer n) (hg : G ⊆ Plane.layer n)
    (hc : C ⊆ Plane.layer n) (hb : B ⊆ Plane.layer n)
    (hx : X ⊆ A) (hd : Disjoint A G)
    (hC : Disjoint C (A ∪ G)) (hB : Disjoint B (A ∪ G)) :
    reading (Plane.record n ∅) X C B ≤ Arm.Opening.Finite.fee (Plane.record n ∅) A C G := by
  rw [Light.price_read n ha hg hd]
  exact reading_mono ((Plane.record_law n).submodular ∅ (empty_subset _)) hx
    (subset_sdiff.mpr ⟨hc,hC⟩) (subset_sdiff.mpr ⟨hb,hB⟩)
    (disjoint_sdiff_self_right.mono_left subset_union_left)

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
