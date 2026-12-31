module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Line
import Mathlib.Tactic.Linarith

/-! Each part of the partition supplies either a genuine circle
or a line through the pivot. Both have removable boundary at every
short turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn

open Real Metric Set Pivot Pivot.Curve
open Strong.Hinge (arc)
open Refined.Cell (Seam circle disk rim_inter rim_union)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {c : Fin 4 → Curve} {D : Set ℂ} {r l s : ℝ}

theorem pieces (p : Curve.Pattern c D) (h : ∀ i, Turn.Support (c i) r) (hs : 0 < s)
    (h₁ : D ∩ ball 0 (2*s) = arc (axis 0) 0 ∩ ball 0 (2*s))
    (h₂ : ∃ i, D ∩ sides r (r/10000) (-1) = (c i).lower ∩ sides r (r/10000) (-1)) :
    Piece D r s := by
  constructor
  · obtain ⟨i,hi⟩ := h₂
    exact ((h i).side.restrict (subset_univ _)).congr hi
  · refine OnSide.restrict (B := ball 0 (2*s)) ?_ (ball_subset_ball (by linarith only [hs]))
    refine OnSide.congr ?_ h₁
    refine .inr ⟨0,by norm_num,fun z _ => ?_⟩
    simp only [lower_iff,Pivot.level,neg_zero,spin_zero,zero_mul,zero_div,zero_sub,neg_pos]
  obtain ⟨J,hJ,hj⟩ := divide h
  refine ⟨J,hJ.trans_lt (by norm_num),?_⟩
  intro t ht a ha hc e he
  have ht' : t ∈ Ioc 0 r := ⟨ht.1,by linarith only [ht.2,(h 0).scale.1]⟩
  obtain ⟨i,hi⟩ := select_side p h hj (cell_margin ht' ha he hc)
  refine ((h i).side.restrict (subset_univ _)).congr ?_
  ext z
  rw [mem_inter_iff,mem_inter_iff]
  exact and_congr_left fun hz => hi z hz.1 (by linarith only [hz.2,ha.2,ht'.1,ht'.2])

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}

theorem rim (p : Curve.Pattern c D) (h : ∀ i, Turn.Support (c i) r)
    (m : Seamless (planeNet G.net)) (hr : Corner.Rotations G ξ) (hl : |l| ≤ 1/10^15) :
    Seam (planeNet G.net) (frontier (swing D l)) := by
  induction p with
  | leaf i =>
    rcases (h i).side.swing (U := univ) hl (fun _ _ => mem_univ _) with hc|⟨a,_,ha⟩
    · obtain ⟨o,R,hR,he⟩ := hc
      have hp := (h i).scale.1.trans_le hR
      simp only [inter_univ] at he
      rcases he with he|he
      · rw [he]
        exact disk m _ hp
      rw [he,frontier_compl,frontier_closedBall _ hp.ne']
      exact circle m _ hp
    have he : swing (c i).lower l = {z : ℂ | z.im < a*z.re} :=
      Set.ext fun z => ha z (mem_univ z)
    rw [he]
    refine (Biarc.line m hr (b := a) (c := -1) (Or.inr (by norm_num)) 0).mono m ?_
      isClosed_frontier
    intro z hz
    have hx : z.im = a*z.re := frontier_lt_subset_eq Complex.continuous_im
      (continuous_const.mul Complex.continuous_re) hz
    change a*z.re + -1*z.im = 0
    linarith only [hx]
  | sup _ _ hi hj => exact rim_union m hi hj
  | inf _ _ hi hj => exact rim_inter m hi hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn
end
