module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Pivot.Station

/-! Charge an arbitrary pair of terminal readings using two masked expansions and a common circular floor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Metric Biarc Pivot
open Pivot.Join (patch Data)
open scoped RealInnerProductSpace

variable {f k : Frame} {a b h L r : ℝ} {y : Space} {z : ℂ} {e : Bool} {p : Patch} {s : Support}

open Refined.Cell (Seam rim_inter rim_union)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T C t u v : ℝ} {F N U : Set ℂ}

local notation "𝓜" => planeNet G.net

open Tent (outer)
open Strong.Opening (frameCharge)
open Collar

theorem tariff [TopologicalSpace.SeparableSpace H] (s : Wing.Setting G ξ T C) :
    Tariff G ξ T C := by
  intro f k a b h L t u v g ht hl hu hv hp e N U w
  obtain ⟨τ,V,⟨q⟩⟩ := s.source
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  let P := patch f k a b L
  let Y := stereo ⁻¹' slit P f b (depth h)
  let W := f.disk (2*L)
  let J := ball (0:ℂ) outer
  let K := ball (0:ℂ) (2*outer)
  have hy : IsOpen Y := (slit_open _ _ _ _).preimage stereo_continuous
  have he := edge_seam m s.rotations g.upright (clip_upright g (depth_small g))
  have hd := slit_seam m s.rotations g.upright (clip_upright g (depth_small g))
  have hi : Y ⊆ W := by
    intro z hz
    exact (pocket g ht (stereo_unit z) hz).1.trans (by linarith only [g.height.2,g.size.1])
  have hj : J ⊆ K := ball_subset_ball (by norm_num [outer])
  have hx := q.planar.spatial_test (q.circles 1 one_pos) (Collar.cyclic q s.circles) hy
    (isBounded_ball.subset (hi.trans g.enclosed))
  refine (initial m he s.vacuum (f.disk_open _) w.upper (spatial_approximable hx) hi
    (bound_core g w) w.nested w.inside (disjoint_core g w)).trans ?_
  have h₁ := expanded s q g ht hp e isOpen_ball hj
  have h₂ := expanded s q g ht hp (!e) (F := K) isOpen_ball (Subset.refl _)
  have h₃ := payment s q g ht hl hp e (hi.trans g.enclosed)
  have h₄ := two_frames q s.vacuum (UniqueCFT.Entropy.PulseWord.Algebra.vacuum q.unit) hx
    ((core_open e P (clip e f b (depth h))).preimage stereo_continuous)
    ((free_open e P (clip e f b (depth h))).preimage stereo_continuous)
    (f.disk_open _) isOpen_ball isOpen_ball hy (f.disk_rim m s.rotations _)
    (Refined.Cell.disk m _ (by norm_num [outer])) hd hi g.enclosed hj
    ((away _ _ _ _ _).preimage stereo) ((apart _ _ _).preimage stereo) isBounded_ball
    (Collar.room g e _) (Collar.push g.upright (clip_upright g (depth_small g) e) e)
  have hm (A : Set ℂ) (ha : IsOpen A) :
      𝓜 (((stereo ⁻¹' free e P (clip e f b (depth h))) ∩ A) \ closure Y) =
      𝓜 ((stereo ⁻¹' core (!e) P (clip (!e) f b (depth h))) ∩ A) := by
    refine Collar.masked m he ha (!e) (free_open _ _ _) subset_union_left ?_
    rw [Bool.not_not]
  rw [hm W (f.disk_open _),hm K isOpen_ball] at h₄
  exact h₄.trans ((add_le_add (add_le_add h₁ h₃) h₂).trans (amount g s.pos hu hv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
