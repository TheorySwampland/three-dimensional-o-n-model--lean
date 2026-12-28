module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Dipole

/-! The two root windows use separate copies, so no lower bound
on the distance between their centers is needed. The free endpoints
may coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward

open NonGaussian Bridge Bridge.Prediction
open NonGaussian.Threshold (axial betaChi_pos)
open NonGaussian.Dipole.Label (Far)
open StatisticalMechanics.PhaseDiagram

local notation "ν" => XY.freeState betaChi
local notation "G" N => freeGraph betaChi_pos.le (box N)

variable {N K s : ℕ} {x y a b c d u : Cell N} {L t S : ℝ}

structure Space (x y : Cell N) (L t S : ℝ) (s : ℕ) : Prop where
  small : (s:ℝ) ≤ t/4
  inner : L ≤ t/4
  outer : t ≤ S
  close : dist y.val x.val ≤ L

structure Placed (x y a b : Cell N) (L : ℝ) (s : ℕ) : Prop where
  offset : Shift s a b
  off : ¬ ball x.val L a
  out : ¬ ball x.val L b
  left : [x.val,a.val,b.val].Pairwise (Far s)
  right : [y.val,a.val,b.val].Pairwise (Far s)
  lower : ∀ p, Kept (ball x.val L) 1 p → axial ν s / 2 ≤ response (G N) p b a

theorem triple_far {p : Site} (hs : (s:ℝ) ≤ t/4) (ha : t ≤ dist a.val x.val)
    (hb : Shift s a b) (hp : dist p x.val ≤ t/4) :
    [p,a.val,b.val].Pairwise (Far s) := by
  have h₁ : 2*(s:ℝ) ≤ dist p a.val := by
    rw [dist_comm]
    linarith only [ha,hs,hp,dist_triangle a.val p x.val]
  have h₂ := hb.distance
  simp [Far]
  have he : (s:ℝ) ≤ dist a.val b.val := by rw [dist_comm,h₂]
  exact ⟨⟨by linarith only [h₁,Nat.cast_nonneg (α := ℝ) s],
    by linarith only [h₁,h₂,dist_triangle p b.val a.val]⟩,he⟩

theorem place (hK : Shrink ν K) (hs : 0 < s)
    (hvol : Prediction.region a.val (K*s) ⊆ box N)
    (hgap : ((K*s : ℕ):ℝ) ≤ t/4) (h : Space x y L t S s) (ha : a ∈ band x.val t S) :
    ∃ b, Placed x y a b L s := by
  have hat := (Finset.mem_filter.mp ha).2.1
  have hl := (dist_nonneg.trans h.close).trans h.inner
  obtain ⟨b,hb,he⟩ := shift hK hs hvol hat (L := L) (by linarith only [hgap,h.inner,hl])
  refine ⟨b,hb,not_lt.mpr (by linarith only [hat,h.inner,hl]),not_lt.mpr ?_,
    triple_far h.small hat hb (by simpa only [dist_self] using hl),
    triple_far h.small hat hb (h.close.trans h.inner),he⟩
  rw [dist_comm]
  linarith only [hat,hb.distance,h.small,h.inner,hl,dist_triangle a.val b.val x.val,
    dist_comm a.val b.val,dist_comm b.val x.val]

theorem Space.external (h : Space x y L t S s) (hu : 2*S ≤ dist u.val x.val) :
    ¬ ball x.val L u := by
  exact not_lt.mpr (by linarith only [h.inner,h.outer,hu,h.close,(show 0 ≤ dist y.val x.val from dist_nonneg)])

theorem Space.clear (h : Space x y L t S s) (ha : a ∈ band x.val t S)
    (hb : Shift s a b) (hu : 2*S ≤ dist u.val x.val) :
    ∀ p ∈ [x.val,y.val,a.val,b.val], Far s u.val p := by
  have he := (Finset.mem_filter.mp ha).2.2
  simp [Far]
  have h₁ : 2*(s:ℝ) ≤ dist u.val a.val := by
    linarith only [he,hu,h.small,h.outer,Nat.cast_nonneg (α := ℝ) s,dist_triangle u.val a.val x.val]
  exact ⟨by linarith only [hu,h.small,h.outer,Nat.cast_nonneg (α := ℝ) s],
    by linarith only [hu,h.small,h.outer,h.inner,h.close,dist_triangle u.val y.val x.val],
    by linarith only [h₁,Nat.cast_nonneg (α := ℝ) s],
    by linarith only [h₁,hb.distance,dist_triangle u.val b.val a.val]⟩

theorem five {p : Site} (hb : Shift s a b) (hd : Shift s c d)
    (h₁ : [p,a.val,b.val].Pairwise (Far s)) (h₂ : [p,c.val,d.val].Pairwise (Far s))
    (hs : (s:ℝ) ≤ t/4) (hac : t ≤ dist a.val c.val) :
    [p,a.val,b.val,c.val,d.val].Pairwise (Far s) := by
  simp at h₁ h₂ ⊢
  obtain ⟨⟨pa,pb⟩,ab⟩ := h₁
  obtain ⟨⟨pc,pd⟩,cd⟩ := h₂
  have ac : Far s a.val c.val := by unfold Far; linarith only [hs,hac,Nat.cast_nonneg (α := ℝ) s]
  have ad : Far s a.val d.val := by
    unfold Far
    linarith only [hs,hac,hd.distance,dist_triangle a.val d.val c.val,Nat.cast_nonneg (α := ℝ) s]
  have bc : Far s b.val c.val := by
    unfold Far
    linarith only [hs,hac,hb.distance,dist_comm a.val b.val,dist_triangle a.val b.val c.val,
      Nat.cast_nonneg (α := ℝ) s]
  have bd : Far s b.val d.val := by unfold Far; rw [hb.parallel hd]; exact ac
  exact ⟨⟨pa,pb,pc,pd⟩,⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
end
