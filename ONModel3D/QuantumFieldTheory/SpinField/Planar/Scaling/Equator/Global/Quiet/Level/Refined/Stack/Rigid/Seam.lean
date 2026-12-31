module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Rigid.Open
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Table.Annulus
import Mathlib.Tactic.Tauto

/-! Removing the seam in a neighbourhood of the transported
boundary suffices. A second open piece stays away from the boundary
and requires no change of coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Rigid

open Set Metric Real Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped ComplexConjugate RealInnerProductSpace

open UniqueCFT.Entropy.PulseWord.Algebra (join_le)

variable {Q : Orth} {P A V : Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}

local notation "M" => planeNet G.net

theorem local_remove (w : Seamless M) (hg : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ)
    (h : Cell.Seam M (frontier P)) (hp : IsOpen P) (hv : closure P ⊆ V)
    (hr : Safe Q V) (hb : Bornology.IsBounded V) (ho : IsOpen V)
    (ha : IsOpen A) :
    M (A ∩ act Q V) ≤ M (A \ frontier (act Q P)) := by
  obtain ⟨f,hf⟩ := hr.chart hb
  obtain ⟨U,_,_,hm⟩ := hf.implement hg hl
  let B := V ∩ f ⁻¹' A
  have hu : B ⊆ V := inter_subset_left
  have he : IsOpen B := hf.continuous.isOpen_inter_preimage ho ha
  have ht : f '' B = A ∩ act Q V := by
    rw [hf.image Subset.rfl]
    ext z
    constructor
    · rintro ⟨x,⟨hx,hz⟩,rfl⟩
      exact ⟨hz,x,hx,rfl⟩
    rintro ⟨hz,x,hx,rfl⟩
    exact ⟨x,⟨hx,hz⟩,rfl⟩
  have hs := hr.mono (subset_closure.trans hv)
  rw [← ht,← hm B hu he,h.remove he (hb.subset hu),hm _ (sdiff_subset.trans hu)
    (he.sdiff isClosed_frontier)]
  apply w.planar.isotone
  rintro _ ⟨x,⟨hx,hn⟩,rfl⟩
  refine ⟨hx.2,fun hc => ?_⟩
  have hk := hs.compact_image (hb.subset (subset_closure.trans hv)) (frontier_subset_closure hc)
  rw [hf.image hv] at hk
  obtain ⟨y,hy,hy'⟩ := hk
  have he' := hf.injOn (hv hy) hx.1 hy'
  subst y
  apply hn
  refine ⟨hy,fun h' => hc.2 ?_⟩
  rw [(hs.open_set hp).interior_eq,hf.image (subset_closure.trans hv)]
  exact mem_image_of_mem f (interior_subset h')

theorem Safe.seam (h : Safe Q P) (hp : IsOpen P) (hb : Bornology.IsBounded P)
    (w : Seamless M) (hg : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ)
    (hc : Cell.Seam M (frontier P)) :
    Cell.Seam M (frontier (act Q P)) := by
  obtain ⟨V,hv,ho,hV,hr⟩ := h.extend hb
  refine ⟨isClosed_frontier,fun {A} ha _ => le_antisymm ?_ (w.planar.isotone sdiff_subset)⟩
  have hi : frontier (act Q P) ⊆ act Q V :=
    frontier_subset_closure.trans ((h.compact_image hb).trans (act_mono Q hv))
  have hn : A ⊆ (A ∩ act Q V) ∪ (A \ frontier (act Q P)) := by
    intro z hz
    by_cases h' : z ∈ frontier (act Q P)
    · exact .inl ⟨hz,hi h'⟩
    exact .inr ⟨hz,h'⟩
  exact (w.planar.isotone hn).trans ((Table.two_open w (ha.inter (hr.open_set ho))
    (ha.sdiff isClosed_frontier)).trans (join_le.mpr
      ⟨local_remove w hg hl hc hp hv hr hV ho ha,le_rfl⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Rigid
end
