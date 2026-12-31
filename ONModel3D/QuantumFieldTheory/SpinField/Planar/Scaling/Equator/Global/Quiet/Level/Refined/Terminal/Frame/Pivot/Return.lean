module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Pivot.Hole

/-! The enlarged cut on the floor absorbs the entire clipped shoulder, including the reverse orientation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Collar

open Set Metric Biarc Pivot
open Pivot.Join (patch Data)
open scoped RealInnerProductSpace

variable {f k : Frame} {a b h L r : ℝ} {y : Space} {z : ℂ} {e : Bool} {p : Patch} {s : Support}

open Tent (outer)
open Strong.Hinge (arc)

theorem roof_distance (g : Data f k a b h L) (hz : z ∈ ball 0 outer)
    (hf : f.score b (stereo z) < 0) (hn : stereo z ∉ (patch f k a b L).above) :
    ‖stereo z-f.base‖ ≤ 30*L ∧ 0 ≤ k.score a (stereo z) := by
  have hh : stereo z ∈ (Support.based f b).reverse.lower := (Support.mem_reverse _).mpr hf
  have hi : 0 ≤ k.score a (stereo z) := by
    by_contra! he
    exact hn ⟨hh,.inl ((Support.mem_reverse _).mpr he)⟩
  refine ⟨?_,hi⟩
  have hp := Strong.Chord.contract z 0
  rw [sub_zero,← axis_base 0] at hp
  have hu : ‖stereo z-f.base‖ ≤ 1/100 := by
    rw [g.base]
    exact (hp.trans (mem_ball_zero_iff.mp hz).le).trans (by norm_num [outer])
  have he : ¬(⟪f.tangent,stereo z⟫ ≤ -(10*L) ∨ 0 ≤ ⟪f.tangent,stereo z⟫) :=
    fun h => hn ((g.off (stereo_unit z) h).2.mpr hh)
  have hx : |⟪f.tangent,stereo z⟫| ≤ 10*L := by
    have hj := lt_of_not_ge (not_or.mp he).1
    have hk := lt_of_not_ge (not_or.mp he).2
    exact abs_le.mpr ⟨hj.le,by linarith only [hk,g.size.1]⟩
  exact (g.central (stereo_unit z) hu (.inl ⟨hf.le,hi⟩)).1.trans
    (by linarith only [hx])

theorem roof_cut (g : Data f k a b h L) (ht : ‖k.normal-f.normal‖ ≤ h/10^8)
    (hz : z ∈ ball 0 outer) (hf : f.score b (stereo z) < 0)
    (hn : stereo z ∉ (patch f k a b L).above) :
    z ∈ hole false f b L := by
  obtain ⟨hd,hk⟩ := roof_distance g hz hf hn
  have hi := (abs_le.mp (drift_estimate g ht (stereo_unit z))).2
  have hj := mul_le_mul g.height.2 hd (norm_nonneg _) (by linarith only [g.pos,g.height.2])
  unfold drift at hi
  refine ⟨(half_free (e := false) (f := f) (b := b) (r := breadth L) (stereo_unit z)).mpr ?_,hz⟩
  change -f.score b (stereo z) < _
  unfold breadth
  linarith only [hi,hj,hk,pow_le_pow_left₀ (norm_nonneg _) hd 2,sq_pos_of_pos g.size.1]

theorem reduced (g : Data f k a b h L) (ht : ‖k.normal-f.normal‖ ≤ h/10^8) (e : Bool) :
    (foot e f b ∩ ball 0 outer) \ closure (hole e f b L) ⊆
      (stereo ⁻¹' core e (patch f k a b L) (clip e f b (depth h))) ∩ ball 0 outer := by
  intro z hz
  have hi := mem_foot.mp hz.1.1
  have hh : z ∉ hole e f b L := fun h => hz.2 (subset_closure h)
  refine ⟨⟨?_,(half_clip (stereo_unit z)).mpr ?_⟩,hz.1.2⟩
  · cases e
    · change 0 < -f.score b (stereo z) at hi
      by_contra hn
      exact hh (roof_cut g ht hz.1.2 (neg_pos.mp hi) hn)
    exact .inl hi
  have hu : depth h < breadth L := by
    unfold breadth depth
    linarith only [pow_le_pow_left₀ g.pos.le g.height.2 2,sq_pos_of_pos g.size.1]
  exact (sub_lt_sub_right hu _).trans_le (le_of_not_gt fun h =>
    hh ⟨(half_free (stereo_unit z)).mpr h,hz.1.2⟩)

def gain (e : Bool) (f k : Frame) (a b h L : ℝ) :=
  ((stereo ⁻¹' core e (patch f k a b L) (clip e f b (depth h))) ∩ ball 0 outer) ∪
    (stereo ⁻¹' slit (patch f k a b L) f b (depth h))

theorem added (g : Data f k a b h L) (ht : ‖k.normal-f.normal‖ ≤ h/10^8)
    {t : ℝ} (hl : 10^16*L ≤ t) (hz : z ∈ gain e f k a b h L) (hn : z ∉ foot e f b) :
    z ∈ f.disk (t/1000000) ∧ -Tent.width L ≤ sign e (f.score b (stereo z)) := by
  rcases hz with hz|hz
  · cases e
    · have hi : f.score b (stereo z) < 0 := (Support.mem_reverse _).mp hz.1.1.1
      exact False.elim (hn (mem_foot.mpr (neg_pos.mpr hi)))
    exact g.display (Y := screen (patch f k a b L) f k a b h)
      observation hl (.inl ⟨hz.1.1,hz.2⟩) hn
  obtain ⟨hd,hf,_⟩ := pocket g ht (stereo_unit z) hz
  refine ⟨hd.trans (by linarith only [hl,g.height.2,g.size.1]),?_⟩
  unfold Tent.width
  cases e <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] <;>
    linarith only [(abs_lt.mp hf).1,(abs_lt.mp hf).2,
      pow_le_pow_left₀ g.pos.le g.height.2 2,sq_nonneg L]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Collar
end
