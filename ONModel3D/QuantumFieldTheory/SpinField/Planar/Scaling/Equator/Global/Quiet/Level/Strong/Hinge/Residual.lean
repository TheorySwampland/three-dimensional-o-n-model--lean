module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Delete

/-! Keep the bulk of the displayed cap and price the two deleted
tips by the opposite circle in their own separate frames. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Set
open Strong.Opening
open Refined.Cell (Seam)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Isolated (planeNet_openLimit)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H} {G : Ground H} {D P F Y A B U X R : Set ℂ}

local notation "𝓜" => planeNet G.net

variable [TopologicalSpace.SeparableSpace H]

theorem residual (m : Seamless 𝓜) (v : Vacuum x) (g : Vacuum G.vacuum)
    (hc : ∀ W, IsOpen W → Set.Nonempty W → Cyclic (𝓜 W) G.vacuum)
    (p : Isolated 𝓜 D F A B X Y) (r : Isolated 𝓜 D R B A X Y)
    (hp : IsOpen P) (hs : Seam 𝓜 (frontier P))
    (ho : IsOpen Y) (hy : Disjoint D Y) (hx : Disjoint X Y) :
    chargeAt x (𝓜 D) (join (𝓜 D) (𝓜 X)) (𝓜 Y) ≤
      chargeAt x (𝓜 (retained D P A B)) (join (𝓜 (retained D P A B)) (𝓜 X)) (𝓜 Y) +
      (frameCharge x 𝓜 (exterior D) F (D ∩ F ∩ A) +
        frameCharge x 𝓜 (exterior D) R (D ∩ R ∩ B)) := by
  let U := 𝓜 (retained D P A B)
  let Z := join U (𝓜 X)
  let I := 𝓜 (chip D P A)
  let J := 𝓜 (chip D P B)
  let Q := join (join Z I) J
  let N (F : Set ℂ) := 𝓜 (retained D P A B ∩ F)
  let K (F : Set ℂ) := join (N F) (𝓜 (exterior F))
  have hm := m.planar
  have hU : U ≤ 𝓜 D := hm.isotone inter_subset_left
  have hI : I ≤ 𝓜 D := hm.isotone (sdiff_subset.trans inter_subset_left)
  have hJ : J ≤ 𝓜 D := hm.isotone (sdiff_subset.trans inter_subset_left)
  have hd := hm.locality hy
  have hz : Apart Z (𝓜 Y) := (hd.mono hU le_rfl).join_left (hm.locality hx)
  have hq : Apart Q (𝓜 Y) :=
    (hz.join_left (hd.mono hI le_rfl)).join_left (hd.mono hJ le_rfl)
  have hZ : Z ≤ Q := (le_join_left Z I).trans (le_join_left _ J)
  have he : join (𝓜 D) (𝓜 X) ≤ Q := by
    refine join_le.mpr ⟨?_,(le_join_right U (𝓜 X)).trans hZ⟩
    have hh := deleted_cover m p.side hp p.hole r.hole hs p.tip r.tip
    exact hh.trans (join_mono (join_mono (le_join_left U (𝓜 X)) le_rfl) le_rfl)
  have hY := open_matrix hm (planeNet_openLimit _) ho
  refine (remove_tips v hY hU he hZ hq).trans (add_le_add le_rfl ?_)
  have hi : N F ≤ Z := (hm.isotone inter_subset_left).trans (le_join_left U _)
  have hj : N R ≤ join Z I :=
    (hm.isotone inter_subset_left).trans ((le_join_left U (𝓜 X)).trans (le_join_left Z I))
  have hR : join Z (𝓜 Y) ≤ K R := by
    have h := r.local_le m hp
    rw [retained_symm] at h
    exact h
  have hK : join (join Z I) (𝓜 Y) ≤ K R := by
    have hh : I ≤ 𝓜 (exterior R) :=
      hm.isotone ((sdiff_subset.trans inter_subset_right).trans r.away)
    exact join_le.mpr ⟨join_le.mpr ⟨(le_join_left _ _).trans hR,
      hh.trans (le_join_right _ _)⟩,(le_join_right _ _).trans hR⟩
  have hs' : Apart (K R) J := by
    have h := r.separate (P := P) m
    rw [retained_symm] at h
    exact h
  have ht := pair v hY
    (open_matrix hm (planeNet_openLimit _) (chip_open (P := P) p.side p.hole))
    (open_matrix hm (planeNet_openLimit _) (chip_open (P := P) p.side r.hole))
    hz (le_refl Q) hi (p.local_le m hp) (p.separate m) hj hK hs'
  have h₂ := r.cost (P := P) m v g hc
  rw [retained_symm] at h₂
  exact ht.trans (add_le_add (p.cost m v g hc) h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
