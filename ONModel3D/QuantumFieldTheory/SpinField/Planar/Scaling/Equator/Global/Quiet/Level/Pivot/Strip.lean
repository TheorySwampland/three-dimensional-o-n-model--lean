module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Cone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Traverse the forward strip in order of decreasing horizontal
coordinate. The reverse strip is absent from every interior frame.
The final frame at the pivot fits inside the deleted cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Metric Real Set
open Refined.Cell (Seam rim_inter rim_union)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

def strip (D W : Set ℂ) (r l t : ℝ) :=
  stage D W r l l ∩ (D ∪ {z : ℂ | t < z.re})

structure Thin (D : Set ℂ) (r : ℝ) : Prop where
  high : ∀ z ∈ D, ‖z‖ < 2*r → 10^15*z.im ≤ ‖z‖
  low : ∀ z ∉ D, ‖z‖ < 2*r → -‖z‖ ≤ 10^15*z.im

structure Strip (D W : Set ℂ) (r l s g : ℝ) : Prop where
  graph : Shallow D r
  arc : IsOpen D
  opened : IsOpen W
  size : r ∈ Ioc (0:ℝ) (1/1000)
  time : l ∈ short
  floor : Thin D r
  roof : Thin (swing D l) r
  room : ∀ t ∈ Ioc 0 r, ball (t:ℂ) (t/100) ⊆ W
  pivot : ball 0 (g/4) ⊆ W
  positive : 0 < g
  inside : g ≤ s
  small : s ≤ r

variable {D W : Set ℂ} {r l s g t a b : ℝ} {z : ℂ}

theorem strip_anti (D W : Set ℂ) (r l : ℝ) : Antitone (strip D W r l) :=
  fun _ _ h => inter_subset_inter_right _ (union_subset_union Subset.rfl
    (fun _ hz => lt_of_le_of_lt h hz))

theorem strip_end (D W : Set ℂ) (r l : ℝ) : strip D W r l r = stage D W r l 0 := by
  ext z
  simp only [strip,stage,sector,mem_inter_iff,mem_union,mem_ofPred_eq,swing_zero]
  refine ⟨fun hz => ⟨⟨⟨hz.2.resolve_right ?_,hz.1.1.1.2⟩,hz.1.1.2⟩,hz.1.2⟩,
    fun hz => ⟨⟨⟨hz.2,hz.1.2⟩,hz.2⟩,.inl hz.1.1.1⟩⟩
  exact fun h => (Complex.re_le_norm z).not_gt ((mem_ball_zero_iff.mp hz.1.2.2).trans h)

namespace Strip

variable (p : Strip D W r l s g)
include p

theorem start : strip D W r l 0 = stage D W r l l := by
  refine inter_eq_self_of_subset_left fun z hz => ?_
  by_cases h : 0 < z.re
  · exact .inr h
  left
  rw [← swing_zero D]
  exact p.graph.left (mem_ball_zero_iff.mp hz.2.2) ⟨le_rfl,by norm_num⟩ p.time p.time.1
    (le_of_not_gt h) hz.2.1

theorem strip_open (t : ℝ) : IsOpen (strip D W r l t) :=
  (stage_open p.arc p.opened _ _ _).inter
    (p.arc.union (isOpen_lt continuous_const Complex.continuous_re))

omit p in
theorem far (t : ℝ) : Disjoint (strip D W r l t) (watch D W (cone s g) r l) :=
  disjoint_left.mpr fun _ hz hx => disjoint_left.mp (reserve_apart (W := W) (P := sector D r l)
    (B := sector D r 0) (A := cone s g)) ⟨hz.1.1.2,hz.1.2⟩ hx

theorem forward {F : Set ℂ} (hw : F ⊆ W)
    (hf : ∀ z ∈ F, 0 ≤ z.re ∨ z ∈ cone s g) :
    Disjoint (watch D W (cone s g) r l) F := by
  refine disjoint_left.mpr fun z hz h => ?_
  rcases hz with hz|hz
  · exact hz (subset_closure (hw h))
  have hx := (hf z h).resolve_right fun ha => hz.2 (subset_closure ha)
  exact hz.1.2 (subset_closure ⟨p.graph.right (mem_ball_zero_iff.mp hz.1.1.2)
    ⟨le_rfl,by norm_num⟩ p.time p.time.1 hx hz.1.1.1,hz.1.1.2⟩)

theorem right_frame (ht : t ∈ Ioc 0 r) (ha : a ≤ t/100) :
    Disjoint (watch D W (cone s g) r l) (ball (t:ℂ) a) := by
  refine p.forward ((ball_subset_ball ha).trans (p.room _ ht)) fun z hz => .inl ?_
  have he := (Complex.abs_re_le_norm (z-(t:ℂ))).trans_lt
    (show ‖z-(t:ℂ)‖ < a by rw [← dist_eq_norm]; exact mem_ball.mp hz)
  rw [Complex.sub_re,Complex.ofReal_re] at he
  linarith only [(abs_lt.mp he).1,ht.1,ha]

theorem last_frame (ha : a ≤ g/4) :
    Disjoint (watch D W (cone s g) r l) (ball 0 a) :=
  p.forward ((ball_subset_ball ha).trans p.pivot)
    fun _ hz => .inr (cone_inside p.positive p.inside (ball_subset_ball ha hz))

theorem added (hz : z ∈ strip D W r l b \ closure (strip D W r l a)) :
    b < z.re ∧ z.re ≤ a ∧ 10^15*|z.im| ≤ 2*z.re := by
  have hh : z ∉ D ∪ {z : ℂ | a < z.re} := fun h => hz.2 (subset_closure ⟨hz.1.1,h⟩)
  have hn : z ∉ D := fun h => hh (.inl h)
  have he := hz.1.1.2
  have hr : ‖z‖ < r := mem_ball_zero_iff.mp he.2
  have hr' := hr.trans_le (by linarith only [p.size.1] : r ≤ 2*r)
  have hm := p.floor.low z hn hr'
  have hu := p.roof.high z he.1 hr'
  have hx : ‖z‖/2 < z.re := by
    rw [← swing_zero D] at hn
    exact (p.graph.wings hr p.time ⟨le_rfl,by norm_num⟩ he.1 hn).resolve_left fun h =>
      hn (p.graph.left hr ⟨le_rfl,by norm_num⟩ p.time p.time.1
        (by linarith only [h,norm_nonneg z]) he.1)
  refine ⟨hz.1.2.resolve_left hn,le_of_not_gt (fun h => hh (.inr h)),?_⟩
  rcases le_total 0 z.im with hi|hi
  · rw [abs_of_nonneg hi]
    linarith only [hx,hu]
  rw [abs_of_nonpos hi]
  linarith only [hx,hm]

theorem short_step (ht : 0 < t) (hs : t/10^12 ≤ a) (hb : t-a ≤ b) :
    strip D W r l b \ closure (strip D W r l t) ⊆ closedBall (t:ℂ) (6*a) := by
  intro z hz
  obtain ⟨hl,hu,hh⟩ := p.added hz
  rw [mem_closedBall,dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
    abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith only [hh,hu,hl,ht,hs,hb]

theorem last_step (ht : 0 < t) :
    strip D W r l 0 \ closure (strip D W r l t) ⊆ closedBall 0 (6*t) := by
  intro z hz
  obtain ⟨hl,hu,hh⟩ := p.added hz
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_pos hl]
  linarith only [hh,hu,ht]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}

local notation "𝓜" => planeNet G.net

omit p in
theorem strip_rim (m : Seamless 𝓜) (hr : Corner.Rotations G ξ)
    (hd : Seam 𝓜 (frontier D)) (hw : Seam 𝓜 (frontier W))
    (hu : Seam 𝓜 (frontier (sector D r l))) (t : ℝ) :
    Seam 𝓜 (frontier (strip D W r l t)) := by
  have hh : Seam 𝓜 (frontier {z : ℂ | t < z.re}) :=
    (Biarc.line_re m hr t).mono m
      (fun _ hz => Eq.symm (frontier_lt_subset_eq continuous_const Complex.continuous_re hz))
      isClosed_frontier
  exact rim_inter m (rim_inter m (rim_inter m hu hw) hu) (rim_union m hd hh)

end Strip
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
