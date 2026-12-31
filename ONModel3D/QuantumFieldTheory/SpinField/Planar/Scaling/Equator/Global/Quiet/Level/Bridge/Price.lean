module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Price a quadratic opening in a pure circular background using
the same hinge bill for the two pivots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Metric Biarc Pivot
open Pivot.Tent (Data View outer chip tip viewing window window_open window_rim
  screen screen_open slab slab_rim view angle arm)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Cell (Seam rim_inter)
open Strong.Opening (frameCharge)
open Strong.Hinge (arc)
open Wing (Setting Amount)
open scoped ENNReal RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}
    {f : Frame} {a x L t T C u : ℝ}

local notation "𝓜" => planeNet G.net

theorem single_screen (f : Frame) (a x L : ℝ) :
    screen f a a x L =
      (Support.based f a).reverse.lower ∩ (ball (center f x) (L/10000) ∩ slab f a L) := by
  ext y
  exact ⟨fun hy => ⟨hy.1.1,hy.2.1,hy.2.2.1⟩,
    fun hy => ⟨⟨hy.1,.inl hy.1⟩,hy.2.1,hy.2.2,hy.2.2⟩⟩

theorem single_rim (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (f : Frame) (a x L : ℝ) :
    Seam 𝓜 (frontier (stereo ⁻¹' screen f a a x L)) := by
  have hp : (Support.based f a).pole ≠ 0 := by
    change f.pole a ≠ 0
    intro he
    have hh := f.pole_dot a a
    rw [he,inner_zero_left] at hh
    linarith only [hh,mul_self_nonneg a]
  have ht : stereo ⁻¹' ball (center f x) (L/10000) = window f x (L/20000) := by
    ext z
    rw [mem_preimage,mem_ball,dist_eq_norm,window,mem_ofPred_eq,
      show 2*(L/20000) = L/10000 by ring]
  rw [single_screen,preimage_inter,preimage_inter,ht]
  exact rim_inter m ((Support.based f a).reverse.seam m hr (neg_ne_zero.mpr hp))
    (rim_inter m (window_rim m hr _ _ _) (slab_rim m hr _ _ _))

theorem single_price [TopologicalSpace.SeparableSpace H]
    (s : Setting G ξ T C) (h : Data f 10 a x L) (ht : t ∈ Icc (10^16*L) arm)
    (ha : Amount (ξ T) 𝓜 t L C a u) (hn : (stereo ⁻¹' screen f a a x L).Nonempty) :
    frameCharge (ξ T) 𝓜 (arc f a) (window f x L) (stereo ⁻¹' screen f a a x L) ≤
      ENNReal.ofReal (9*u) := by
  obtain ⟨_,_,⟨q⟩⟩ := s.source
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have hv := view f a a x L
  have hd : Disjoint (stereo ⁻¹' (single f a).below) (stereo ⁻¹' screen f a a x L) := by
    rw [single_below,single_screen]
    exact disjoint_left.mpr fun _ hz hy => (Support.mem_reverse _ |>.mp hy.1).not_ge
      (le_of_lt hz)
  obtain ⟨k,j,p⟩ := single_pair h hv hd
  have hy := (component (f.base-north) 0).trans h.pole
  change |f.base 0-1| ≤ 1/10^40 at hy
  have hp := h.length.1
  have hi : f.disk t ⊆ ball 0 outer :=
    fun z hz => h.large (lt_of_lt_of_le (show ‖stereo z-f.base‖ < t from hz) ht.2)
  have hh : arc f a = stereo ⁻¹' (single f a).below := by rw [single_below]; rfl
  rw [hh]
  refine le_trans (p.price q s.vacuum s.rotations s.line s.circles s.pos s.uniform
    (screen_open _ _ _ _ _) hn (window_open _ _ _)
    (window_rim m s.rotations _ _ _) (single_rim m s.rotations _ _ _ _)
    (by norm_num [angle]) (by unfold Tent.turn angle; linarith only [h.length.2])
    (by unfold tip chip; positivity) h.small_tip ha.negative ha.negative ha.positive ha.positive
    (o := f) rfl (by linarith only [(abs_le.mp hy).1]) hi ?_ ha.large) (ha.bound hp)
  intro z hz he
  have hz' := hz.resolve_left (fun h' => he (hh.symm ▸ h'.1))
  have hh' := h.near (show z ∈ window f x L from (hv.near _ hz').trans_lt
    (by linarith only [hp]))
  exact ⟨show ‖stereo z-f.base‖ < t/1000000 by linarith only [hh',hp,ht.1],
    (abs_le.mp (hv.floor _ hz')).1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
