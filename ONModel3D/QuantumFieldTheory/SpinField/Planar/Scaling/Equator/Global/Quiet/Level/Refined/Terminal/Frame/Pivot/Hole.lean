module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Pivot.Foot

/-! The floor cut admits a reverse reading in the middle disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Collar

open Set Metric Biarc Pivot
open Pivot.Join (patch Data)
open scoped RealInnerProductSpace

variable {f k : Frame} {a b h L r : ℝ} {y : Space} {z : ℂ} {e : Bool} {p : Patch} {s : Support}

open Filter
open Tent (outer)
open scoped Topology

theorem hole_shift (g : Data f k a b h L) (e : Bool) :
    Push (foot (!e) f b ∪ hole e f b L) (ball 0 (outer/4))
      ((foot e f b ∩ ball 0 outer) \ closure (hole e f b L)) := by
  refine ⟨direction (!e),?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < outer/4 by norm_num [outer]))] with t ht hi
  have ht' : 0 < t := ht
  have hi' : t < outer/4 := hi
  intro z hz hn
  have hh := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hz)
  have hm : outer/4 ≤ 1/10000 := by norm_num [outer]
  have hj : t ∈ Ioc (0:ℝ) (1/10000) := ⟨ht',hi'.le.trans hm⟩
  have hb : z ∈ ball 0 outer := mem_ball_zero_iff.mpr
    (hh.trans_lt (by norm_num [outer]))
  have hv := half_rise (e := !e) (foot_upright g) (hh.trans hm) hj (fun h => hn (.inl h))
  have hw := half_rise (e := !e) (clip_upright g (breadth_small g) e) (hh.trans hm)
    hj (fun h => hn (.inr ⟨h,hb⟩))
  rw [Bool.not_not] at hv hw
  have hd := (half_apart e (clip e f b (breadth L))).preimage stereo
  have hc := off_closure ((half_open _ _).preimage stereo_continuous)
    (hd.mono_right inter_subset_left : Disjoint _ (hole e f b L))
  refine ⟨⟨hv,mem_ball_zero_iff.mpr ?_⟩,disjoint_left.mp hc hw⟩
  exact (translate_bound (!e) z ht').trans_lt
    ((add_lt_add_of_le_of_lt hh hi').trans (by norm_num [outer]))

open Refined.Cell (Seam rim_inter rim_union)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T C t u v : ℝ} {F N U : Set ℂ}

local notation "𝓜" => planeNet G.net

theorem hole_chip (g : Data f k a b h L) (m : Seamless 𝓜) (hr : Corner.Rotations G ξ)
    (e : Bool) : Chip 𝓜 (foot e f b) (foot (!e) f b) (ball 0 outer)
      (ball 0 (outer/4)) (hole e f b L) := by
  have he := Refined.Cell.disk m (0:ℂ) (show 0 < outer by norm_num [outer])
  refine ⟨foot_open _ _ _,foot_open _ _ _,isOpen_ball,isOpen_ball,hole_open _ _ _ _,he,
    Refined.Cell.disk m _ (by norm_num [outer]),
    rim_inter m (half_seam m hr (clip_upright g (breadth_small g) e) (!e)) he,
    half_seam m hr (foot_upright g) e,isBounded_ball,feet _ _ _,?_,inter_subset_right,
    foot_inside g e,ball_subset_ball (by norm_num [outer]),foot_room g e,hole_shift g e⟩
  intro z hz
  by_contra hn
  have hh := (mem_ball_zero_iff.mp hz.1.2).le.trans (show outer ≤ 1/10000 by norm_num [outer])
  exact hz.2 (foot_closure (foot_upright g) hh hn)

def orient (e : Bool) (f : Frame) := if e then f else opposite f

theorem orient_base (e : Bool) (f : Frame) : (orient e f).base = f.base := by
  cases e <;> rfl

theorem orient_disk (e : Bool) (f : Frame) (t : ℝ) : (orient e f).disk t = f.disk t := by
  cases e <;> rfl

theorem orient_score (e : Bool) (f : Frame) (b : ℝ) (y : Space) :
    (orient e f).score (sign e b) y = sign e (f.score b y) := by
  cases e
  · change (opposite f).score (-b) y = -f.score b y
    rw [Frame.score_eq,Frame.score_eq,opposite,inner_neg_left]
    ring
  rfl

theorem foot_eq (e : Bool) (f : Frame) (b : ℝ) :
    foot e f b = Strong.Hinge.arc (orient e f) (sign e b) := by
  ext z
  rw [mem_foot,Strong.Hinge.arc,mem_ofPred_eq,orient_score]

theorem anchor (g : Data f k a b h L) (e : Bool) :
    -(3/4:ℝ) ≤ (orient e f).base 0 := by
  rw [orient_base,g.base,north,triple_zero]
  norm_num

theorem hole_display (g : Data f k a b h L) (ht : t ∈ Icc (10^16*L) Tent.arm)
    (e : Bool) : Strong.Hinge.Display (orient (!e) f) (sign (!e) b) t (Tent.width L)
      (ball 0 (outer/4)) (foot e f b ∩ hole e f b L) := by
  refine ⟨anchor g _,isOpen_ball,by rw [orient_disk]; exact arc_room g ht.2,
    (foot_open _ _ _).inter (hole_open _ _ _ _),?_,?_⟩
  · rw [orient_disk]
    intro z hz
    exact (inside_hole g hz).1.trans (by linarith only [g.size.1,ht.1])
  intro z hz
  rw [orient_score,sign_not]
  exact ⟨neg_le_neg (inside_hole g hz).2,neg_nonpos.mpr (mem_foot.mp hz.1).le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Collar
end
