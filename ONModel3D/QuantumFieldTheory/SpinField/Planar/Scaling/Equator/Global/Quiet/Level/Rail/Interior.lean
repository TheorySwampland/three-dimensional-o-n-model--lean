module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Move
import Mathlib.Tactic.Linarith

/-! Compare the middle pair of conditioning algebras to the
translated arc. Only the middle tangent and the lower supporting
circle are removed when separating the opposite strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail

open Set Real Biarc Wing Bridge
open Strong.Hinge (arc)
open Strong.Opening (union_net)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {W : VonNeumannAlgebra H}
    {P Q X : Set ℂ} {f g : Frame} {R s d w b : ℝ} {p q : ℝ × ℝ}

local notation "𝓜" => planeNet G.net

theorem probe_split (h : Bracket P Q X f g R s d w b p q)
    (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (hp : IsOpen P) (hq : IsOpen Q) :
    𝓜 (upper P Q f g R w b q) ≤ join (𝓜 (common P f R s)) (𝓜 (probe f R)) := by
  have ht := spherical m hr (norm_ne_zero_iff.mp (f.norm_tangent.trans_ne one_ne_zero)) 0
  have hn : f.pole (-8) ≠ 0 := by
    intro he
    have hi := f.pole_dot (-8) (-8)
    rw [he,inner_zero_left] at hi
    norm_num at hi
  have hs := ht.union (spherical m hr hn (-8))
  rw [hs.unbounded m (upper_open hp hq _ _ _ _ _ _),
    ← union_net m (common_open hp _ _ _) (probe_open _ _)]
  apply m.planar.isotone
  intro z hz
  have hd := h.top hz.1
  rcases lt_or_gt_of_ne (show coord f (stereo z) ≠ 0 from fun he => hz.2 (.inl he)) with hi|hi
  · exact .inl (.inr ⟨⟨h.inside ⟨hz.1,hi⟩,hd⟩,hi⟩)
  have hu : f.score (-8) (stereo z) ≠ 0 := fun he =>
    hz.2 (.inr (sub_eq_zero.mp he).symm)
  rcases lt_or_gt_of_ne hu with hh|hh
  · exact .inr ⟨hd,hi,h.fixed z hz.1 hi,hh⟩
  exact .inl (.inl ⟨hd,.inl hh⟩)

theorem inner_cover [TopologicalSpace.SeparableSpace H]
    (h : Bracket P Q X f g R s d w b p q) (m : Seamless 𝓜)
    (hr : Corner.Rotations G ξ) (hp : IsOpen P) (hq : IsOpen Q)
    (hd : 0 ≤ d) (hw : W ≤ (𝓜 (f.disk R)).commutant) :
    Tip.Covers (join (𝓜 (lower P f g R s w b p)) W) (join (𝓜 (upper P Q f g R w b q)) W)
      (𝓜 X) (join (𝓜 (slab f R s)) W) (join (𝓜 (slab f R (s+d))) W) (𝓜 (probe f R)) := by
  have hy := m.planar.matrix _ (probe_open f R)
    ((f.disk_bounded h.anchor h.size).subset inter_subset_left)
  have hh : Disjoint (slab f R (s+d)) (probe f R) := by
    refine disjoint_left.mpr fun z hz hn => ?_
    rcases hz.2 with he|he
    · exact (show f.score (-8) (stereo z) < 0 from hn.2.2.2).not_ge (le_of_lt he)
    exact disjoint_left.mp (probe_disjoint _ _) hn he.1
  have ht : Apart W (𝓜 (probe f R)) :=
    hw.trans (anti (m.planar.isotone inter_subset_left))
  refine ⟨hy,(m.planar.locality hh).join_left ht,join (𝓜 (common P f R s)) W,
    join_mono (m.planar.isotone subset_union_left) le_rfl,
    join_mono (m.planar.isotone subset_union_left) le_rfl,?_,?_⟩
  · exact join_le.mpr ⟨(probe_split h m hr hp hq).trans (join_mono (le_join_left ..) le_rfl),
      (le_join_right ..).trans (le_join_left ..)⟩
  have hi := h.entered hd
  exact join_le.mpr ⟨join_mono (m.planar.isotone (subset_union_left.trans hi)) le_rfl,
    (m.planar.isotone (subset_union_right.trans hi)).trans (le_join_left ..)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail
end
