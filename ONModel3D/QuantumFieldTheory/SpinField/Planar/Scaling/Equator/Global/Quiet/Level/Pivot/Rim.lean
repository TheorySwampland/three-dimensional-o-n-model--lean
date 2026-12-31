module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Collar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The retained depth need only have removable levels near the cut.
There every positive level belongs to one of the two offsets of a
marked circle, or to one of the two edges of the radial collar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Collar

open Metric Set
open Read.Cut (depth bed local_bed closed_inside closed_outside)
open Strong.Opening (inset level_frontier)
open Strong.Taper (absolute_rim soften)
open Refined.Cell (Seam rim_inter)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {N : Set ℂ} {c x z : ℂ} {b d s : ℝ}

local notation "𝓜" => planeNet G.net

theorem radius_rim (m : Seamless 𝓜) (p : ℂ) (a : ℝ) : Seam 𝓜 (sphere p a) := by
  refine (Biarc.quadratic_seam m one_ne_zero (-2*p.re) (-2*p.im) (‖p‖^2-a^2)).mono
    m ?_ isClosed_sphere
  intro y hy
  rw [mem_sphere,dist_eq_norm] at hy
  change 1*‖y‖^2 + -2*p.re*y.re + -2*p.im*y.im + (‖p‖^2-a^2) = 0
  simp only [← hy,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

variable (g : Pair N c d)

theorem offset_rim (m : Seamless 𝓜) (a : ℝ) : Seam 𝓜 {z | offset g z = a} := by
  refine (radius_rim m c (a+g.cross.radius)).mono m ?_
    (isClosed_eq (offset_lip g).continuous continuous_const)
  exact fun _ hz => mem_sphere.mpr (sub_eq_iff_eq_add.mp hz)

theorem buffer_rim (m : Seamless 𝓜) (b a : ℝ) : Seam 𝓜 {z | buffer g b z = a} := by
  refine (absolute_rim m (offset_lip g).continuous (offset_rim g m) (300000*b-a)).mono
    m ?_ (isClosed_eq (buffer_lip g b).continuous continuous_const)
  intro z hz
  change 300000*b - |offset g z| = a at hz
  change |offset g z| = _
  linarith only [hz]

theorem cut_rim (m : Seamless 𝓜) (b a : ℝ) : Seam 𝓜 {z | |cut g b z| = a} := by
  refine absolute_rim m (cut_lip g b).continuous (fun x => ?_) a
  have hs := offset_rim g m
  refine ((hs x).union ((hs (1000*(x+60*b))).union (hs (1000*(x-60*b))))).mono m ?_
    (isClosed_eq (cut_lip g b).continuous continuous_const)
  rintro z (hz : cut g b z = x)
  unfold cut soften at hz
  let y := offset g z
  rcases min_choice (max y (y/1000-60*b)) (y/1000+60*b) with he|he
  · have hh : max y (y/1000-60*b) = x := he.symm.trans hz
    rcases max_choice y (y/1000-60*b) with hu|hu
    · exact .inl (hu.symm.trans hh)
    exact .inr (.inl (show y = 1000*(x+60*b) by linarith only [hu.symm.trans hh]))
  have hh : y/1000+60*b = x := he.symm.trans hz
  exact .inr (.inr (show y = 1000*(x-60*b) by linarith only [hh]))

theorem frontier_rim (m : Seamless 𝓜) (hn : Seam 𝓜 (frontier N)) (b : ℝ) :
    Seam 𝓜 (frontier (inset (retained g b) 0)) := by
  rw [retained_zero]
  exact rim_inter m (rim_inter m hn (Refined.Cell.disk m _ g.size))
    (level_frontier m (buffer_lip g b).continuous (buffer_rim g m b 0))

private theorem identify {a s : ℝ} (hs : 0 < s)
    (h : ∀ t ∈ Icc 0 s, t < s ↔ t < a) : a = s := by
  apply le_antisymm (le_of_not_gt fun he => lt_irrefl _ ((h _ ⟨hs.le,le_rfl⟩).mpr he))
  have ha := (h _ ⟨le_rfl,hs.le⟩).mp hs
  by_contra! he
  exact lt_irrefl _ ((h _ ⟨ha.le,he.le⟩).mp he)

variable {g}

namespace Wide

variable (h : Wide g b)
include h

theorem mark_rim (m : Seamless 𝓜) (hs : s ∈ Ioo 0 b) (i : ↥g.cross.points) :
    ∃ A, Seam 𝓜 A ∧ ∀ z, dist z i.val ≤ 40000000*b → depth N c d z = s → z ∈ A := by
  obtain ⟨p,R,hr,hp,hg⟩ := g.circle i.val i.property
  refine ⟨_,(radius_rim m p (R-s)).union (radius_rim m p (R+s)),?_⟩
  intro z hz hd
  have hi : s < dist z p := by
    have hh := dist_triangle i.val z p
    rw [dist_comm i.val z] at hh
    linarith only [hh,hp,hz,h.large,h.pos,hs.2,hr]
  have hw : dist z c + s < d := by
    linarith only [dist_triangle z i.val c,g.cross.on _ i.property,g.cross.mid.2,h.large,hz,hs.2,h.pos]
  have hu : dist z i.val + s < 100*(1/100000)*d := by
    linarith only [h.large,hz,hs.2,h.pos]
  rcases hg with hg|hg
  · left
    have he : R - dist z p = s := by
      apply identify hs.1
      intro t ht
      have hh := (local_bed (c := c) (d := d) (x := z) (s := t) g.opened hg
        (by linarith only [hu,ht.2]) (by linarith only [hw,ht.2])).trans
        (closed_inside ht.1 (ht.2.trans_lt hi))
      change t < depth N c d z ↔ dist z p < R-t at hh
      rw [hd] at hh
      exact hh.trans (by constructor <;> intro h <;> linarith only [h])
    exact mem_sphere.mpr (by linarith only [he])
  right
  have he : dist z p - R = s := by
    apply identify hs.1
    intro t ht
    have hh := (local_bed (c := c) (d := d) (x := z) (s := t) g.opened hg
      (by linarith only [hu,ht.2]) (by linarith only [hw,ht.2])).trans
      (closed_outside ht.1 (ht.2.trans_lt hi))
    change t < depth N c d z ↔ ¬ dist z p ≤ R+t at hh
    rw [hd,not_le] at hh
    exact hh.trans (by constructor <;> intro h <;> linarith only [h])
  exact mem_sphere.mpr (by linarith only [he])

theorem retained_rim (m : Seamless 𝓜) (hs : s ∈ Ioo 0 b) :
    Seam 𝓜 {z | retained g b z = s} := by
  choose A hA hh using h.mark_rim m hs
  refine ((buffer_rim g m b s).union (Seam.family hA)).mono m ?_
    (isClosed_eq (retained_lip g b).continuous continuous_const)
  rintro z (hz : min (depth N c d z) (buffer g b z) = s)
  rcases min_choice (depth N c d z) (buffer g b z) with he|he
  · have hd := he.symm.trans hz
    have hp : s ≤ buffer g b z := hz.ge.trans (min_le_right _ _)
    unfold buffer at hp
    obtain ⟨i,hi⟩ := h.shell (z := z) (by linarith only [hp,hs.1])
      (by linarith only [hd,hs.1]) (by linarith only [hd,hs.2,h.pos])
    exact .inr (mem_iUnion.mpr ⟨i,hh i z hi hd⟩)
  exact .inl (he.symm.trans hz)

end Wide
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Collar
end
