module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Bracket
import UniqueCFT.Entropy.Contact.Motion
import Mathlib.Tactic.Linarith

/-! Move only the bounded part of the interior comparison. The
exterior background is carried by its algebra, so no chart at
the missing point of the sphere is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail

open Set Real Biarc Wing Bridge
open Strong.Hinge (arc)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (conjugate conjugate_commutant conjugate_mono)
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T R s d a : ℝ} {f j : Frame}

local notation "𝓜" => planeNet G.net

theorem slide_move (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (v : Vacuum (ξ T))
    (u : Frame.Move G ξ j f) (hR : R ≤ 1/100) (a c : ℝ) :
    ∃ W : VonNeumannAlgebra H, W ≤ (𝓜 (f.disk R)).commutant ∧
      ∀ s d : ℝ, a ≤ s → 0 ≤ d →
        chargeAt (ξ T) (join (𝓜 (slab f R s)) W)
          (join (𝓜 (slab f R (s+d))) W) (𝓜 (probe f R)) =
            Bridge.reading (ξ T) 𝓜 j R a c d s := by
  have hi (k : Frame) : k.disk R ⊆ k.disk (1/100) := fun _ hz => lt_of_lt_of_le hz hR
  have hd := u.region (j.disk_open _) (hi j) (hi f) fun z hz => by
    simp only [Frame.disk,mem_ofPred_eq,u.distance hz]
  have hs (s : ℝ) : conjugate u.unitary (𝓜 (slab j R s)) = 𝓜 (slab f R s) := by
    refine u.region (slab_open _ _ _) (inter_subset_left.trans (hi j))
      (inter_subset_left.trans (hi f)) ?_
    intro z hz
    simp only [slab,profile,Frame.disk,arc,gate,coord,mem_inter_iff,mem_union,mem_ofPred_eq,
      u.distance hz,u.score hz,u.tangent z hz]
  have hy : conjugate u.unitary (𝓜 (probe j R)) = 𝓜 (probe f R) := by
    refine u.region (probe_open _ _) (inter_subset_left.trans (hi j))
      (inter_subset_left.trans (hi f)) ?_
    intro z hz
    simp only [probe,Frame.disk,arc,coord,mem_inter_iff,mem_ofPred_eq,
      u.distance hz,u.score hz,u.tangent z hz]
  refine ⟨conjugate u.unitary (𝓜 (far j R c)),?_,?_⟩
  · rw [← hd,conjugate_commutant]
    apply conjugate_mono
    apply m.planar.locality
    exact disjoint_left.mpr fun z hz hh => (show R < ‖stereo z-j.base‖ from hz.2).not_ge
      (le_of_lt hh)
  intro s d ha hd'
  have ht := ha.trans (le_add_of_nonneg_right hd')
  rw [Bridge.reading,max_eq_right ha,max_eq_right ht,region_net m hr ha,region_net m hr ht]
  change _ = chargeAt (ξ T) (join (𝓜 (slab j R s)) (𝓜 (far j R c)))
    (join (𝓜 (slab j R (s+d))) (𝓜 (far j R c))) (𝓜 (probe j R))
  conv_rhs => rw [← chargeAt_conjugate u.unitary v.unit,u.source,
    conjugate_join,conjugate_join,hs,hs,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail
end
