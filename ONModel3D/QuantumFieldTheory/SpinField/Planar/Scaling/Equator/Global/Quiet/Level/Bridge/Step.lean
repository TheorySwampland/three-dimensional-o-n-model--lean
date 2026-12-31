module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A short advance of the cutoff is a single window reading.
The bound also applies when the old and new conditions coincide
with a prescribed arc only inside the measurement disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Biarc Wing
open Pivot.Tent (Data Slice window window_open window_rim arm)
open Refined.Cell (Seam rim_inter)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal RealInnerProductSpace

namespace Tail

variable {f : Frame} {N U Z : Set ℂ} {a b R l x u t C T v : ℝ} {z : ℂ}
    (h : Tail f a b R l N U Z)
include h

theorem slice (hx : x ∈ Ico (-l) 0) (hu : u ≤ x+Wing.length x/50000)
    (g : Data f b a x (Wing.length x)) :
    Slice f b a x (Wing.length x)
      (atCut f N U x ∩ window f x (Wing.length x))
      (atCut f N U u ∩ window f x (Wing.length x)) := by
  have hi {z : ℂ} (hz : z ∈ window f x (Wing.length x)) := h.inside hx hz
  have hh {z : ℂ} (hz : z ∈ atCut f N U u) (hd : z ∈ window f x (Wing.length x)) :
      0 < f.score b (stereo z) :=
    (h.right z (hi hd).1 (hi hd).2).mp (stage_subset h.mono hz)
  constructor
  · exact fun z hz he => ⟨.inl ((h.left _ (hi hz).1 (hi hz).2).mpr he),hz⟩
  · exact fun z hz ht he =>
      ⟨.inr ⟨(h.right _ (hi hz).1 (hi hz).2).mpr he,ht,(hi hz).2⟩,hz⟩
  · exact fun _ hz hd _ => hh hz.1 hd
  · intro z hz hd ht
    refine (h.left z (hi hd).1 (hi hd).2).mp (hz.1.resolve_right ?_)
    exact fun he => (show coord f (stereo z) < u from he.2.1).not_ge (hu.trans ht)
  intro z hz hd
  have hb := hh hz.1 hd
  rw [f.score_chord b (stereo_unit z)] at hb
  rw [f.score_chord a (stereo_unit z)]
  linarith only [hb,pow_le_pow_left₀ (norm_nonneg _) (g.near hd) 2,
    mul_le_mul_of_nonneg_right (abs_le.mp h.floor).1 (sq_nonneg ‖stereo z-f.base‖),
    mul_le_mul_of_nonneg_right (abs_le.mp h.roof).2 (sq_nonneg ‖stereo z-f.base‖),
    sq_nonneg (Wing.length x)]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {ξ : ℝ → H}

local notation "𝓜" => planeNet G.net

theorem step (s : Setting G ξ T C)
    (hn : IsOpen N) (ho : IsOpen U)
    (hs : Seam 𝓜 (frontier N)) (hs' : Seam 𝓜 (frontier U))
    (hx : x ∈ Ico (-l) 0) (hu : u ∈ Icc x (x+Wing.length x/50000))
    (ht : t ∈ Icc (10^16*Wing.length x) arm)
    (ha : Amount (ξ T) 𝓜 t (Wing.length x) C a v)
    (hb : Amount (ξ T) 𝓜 t (Wing.length x) C b v) :
    chargeAt (ξ T) (𝓜 (atCut f N U x)) (𝓜 (atCut f N U u)) (𝓜 Z) ≤ ENNReal.ofReal (9*v) := by
  obtain ⟨_,_,⟨q⟩⟩ := s.source
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have g := h.data hx ha.nonzero hb.nonzero
  have hw := window_open f x (Wing.length x)
  have hw' := window_rim m s.rotations f x (Wing.length x)
  have hm := Metric.isBounded_ball.subset g.enclosed
  have hi : atCut f N U x ⊆ atCut f N U u := stage_mono _ _ _ _ _ hu.1
  have he := stage_rim m s.rotations hs hs' f f x 0
  have ho' (y : ℝ) : IsOpen (atCut f N U y) := stage_open hn ho _ _ _ _
  refine (window_charge m s.circles q.unit s.vacuum (ho' _) (ho' _) hw hm he hw' hi
    (h.apart.mono_left (stage_subset h.mono))
    (h.remote.mono_right (fun _ hz => (h.inside hx hz).2)) (h.window_gap hx hu.2)).trans ?_
  exact (g.readout q s.vacuum s.rotations s.line s.circles s.pos s.uniform (hb.budget ha ht)
    (h.slice hx hu.2 g) ((ho' _).inter hw) ((ho' _).inter hw) (hm.subset inter_subset_right)
    (rim_inter m he hw') (inter_subset_inter_left _ hi) inter_subset_right
    (Set.Subset.refl _) (sdiff_subset.trans inter_subset_right)).trans
      (hb.bound (length_pos hx.2))

end Tail

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
