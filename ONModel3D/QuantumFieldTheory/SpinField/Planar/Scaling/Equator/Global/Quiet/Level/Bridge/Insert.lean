module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Compare
import Mathlib.Tactic.Linarith

/-! Insert a common piece of the half-plane before making the
separated-band measurement. The price of this insertion depends
only on the circular condition in its own window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Metric Biarc Pivot
open Pivot.Tent (Data screen view window window_open window_rim arm)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Refined.Cell (Seam)
open Strong.Opening (frameCharge separate_frame)
open Strong.Hinge (arc)
open Wing (Setting Amount)
open scoped ENNReal RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {ξ : ℝ → H}
    {f : Frame} {a x L t T C u : ℝ} {N U V J Z F Y D : Set ℂ}

local notation "𝓜" => planeNet G.net

omit [TopologicalSpace.SeparableSpace H] in
theorem frame_change (m : Seamless 𝓜) (v : Vacuum (ξ T))
    (hn : IsOpen N) (hu : IsOpen U) (hf : IsOpen F) (hb : Bornology.IsBounded F)
    (hs : Seam 𝓜 (frontier N)) (ht : Seam 𝓜 (frontier F))
    (hi : N ⊆ U) (hd : Disjoint U Z) (hz : Disjoint Z F)
    (he : N ∩ F = D ∩ F) (hw : U \ closure N ⊆ F) (hy : 𝓜 (U \ closure N) ≤ 𝓜 Y) :
    chargeAt (ξ T) (𝓜 N) (𝓜 U) (𝓜 Z) ≤ frameCharge (ξ T) 𝓜 D F Y := by
  have hp := m.planar.locality (show Disjoint N (U \ closure N) from
    Set.disjoint_left.mpr fun _ h h' => h'.2 (subset_closure h))
  have ha := m.planar.locality hd
  have hj := m.planar.matrix _ (hu.sdiff isClosed_closure) (hb.subset hw)
  have hq : Apart (𝓜 F).commutant (𝓜 (U \ closure N)) := anti (m.planar.isotone hw)
  have hc := hp.mono (m.planar.isotone (show N ∩ F ⊆ N from inter_subset_left)) le_rfl
  rw [gain_join m hn hu hi hs,frameCharge,← he]
  refine (FiniteChain.info_le v.finite v.unit (adjoins _) hj hp.symm
    (ha.mono (m.planar.isotone sdiff_subset) le_rfl)
    (ha.mono (m.planar.isotone hi) le_rfl)).trans ?_
  refine (chargeAt_le_of_interval v.unit (m.planar.isotone (show N ∩ F ⊆ N from inter_subset_left))
    (join_le.mpr ⟨separate_frame m hn hf ht,
      (m.planar.locality hz).trans (le_join_right ..)⟩) hp (hc.join_left hq)).trans ?_
  exact chargeAt_mono _ _ _ hy

theorem insert_strip (s : Setting G ξ T C) (h : Data f 10 a x L)
    (ht : t ∈ Icc (10^16*L) arm) (ha : Amount (ξ T) 𝓜 t L C a u)
    (hn : IsOpen N) (hj : IsOpen J)
    (hs : Seam 𝓜 (frontier N)) (hi : N ⊆ U) (hd : Disjoint (U ∪ J) Z)
    (hz : Disjoint Z (window f x L))
    (he : N ∩ window f x L = arc f a ∩ window f x L)
    (hw : ∀ z ∈ J, z ∉ N → stereo z ∈ Tent.tube f a a x L) :
    chargeAt (ξ T) (𝓜 N) (𝓜 U) (𝓜 Z) ≤ ENNReal.ofReal (9*u) +
      chargeAt (ξ T) (𝓜 (N ∪ J)) (𝓜 (U ∪ J)) (𝓜 Z) := by
  obtain ⟨_,_,⟨q⟩⟩ := s.source
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have hv := m.planar.locality hd
  have hg : N ⊆ U ∪ J := hi.trans subset_union_left
  refine (chargeAt_le_of_interval s.vacuum.unit le_rfl (m.planar.isotone subset_union_left)
    (hv.mono (m.planar.isotone hg) le_rfl) hv).trans ?_
  refine (chargeAt_subadditive s.vacuum.unit hv (m.planar.isotone subset_union_left)
    (m.planar.isotone (union_subset_union hi (Set.Subset.refl J)))).trans (add_le_add ?_ le_rfl)
  have hw' : (N ∪ J) \ closure N ⊆ window f x L := by
    intro z hz'
    have hn' : z ∉ N := fun hh => hz'.2 (subset_closure hh)
    have hh := (hw z (hz'.1.resolve_left hn') hn').1
    rw [mem_ball,dist_eq_norm] at hh
    exact hh.trans (by linarith only [h.length.1])
  have hy : 𝓜 ((N ∪ J) \ closure N) ≤ 𝓜 (stereo ⁻¹' screen f a a x L) := by
    have hm := (h.seams m s.rotations).1
    rw [hm.unbounded m ((hn.union hj).sdiff isClosed_closure)]
    apply m.planar.isotone
    intro z hz'
    have hn' : z ∉ N := fun hh => hz'.1.2 (subset_closure hh)
    have hh := hw z (hz'.1.1.resolve_left hn') hn'
    have hx : stereo z ∉ (Support.based f a).lower := fun ha' =>
      hn' ((he.symm.subset ⟨ha',hw' hz'.1⟩).1)
    rw [single_screen]
    exact ⟨Tent.no_edge (fun h' => hz'.2 (.inl (.inl h'))) hx,hh.1,hh.2.1⟩
  rcases (stereo ⁻¹' screen f a a x L).eq_empty_or_nonempty with hh|hh
  · rw [hh] at hy
    have eq : 𝓜 (N ∪ J) = 𝓜 N := by
      rw [gain_join m hn (hn.union hj) subset_union_left hs]
      exact le_antisymm (join_le.mpr ⟨le_rfl,hy.trans (m.planar.isotone (empty_subset N))⟩)
        (le_join_left ..)
    rw [eq,chargeAt_self]
    exact bot_le
  refine (frame_change m s.vacuum hn (hn.union hj) (window_open _ _ _)
    (isBounded_ball.subset h.enclosed) hs (window_rim m s.rotations _ _ _)
    subset_union_left (hd.mono_left (union_subset_union hi (Set.Subset.refl J))) hz he hw' hy).trans ?_
  exact single_price s h ht ha hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
