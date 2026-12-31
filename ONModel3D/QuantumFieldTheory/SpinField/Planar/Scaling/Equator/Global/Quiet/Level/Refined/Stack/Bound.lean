module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Trap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Charge
import Mathlib.Tactic.Positivity

/-! Charge the two clipped changes to the entire positive side and the separated negative receiver. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open Strong.Opening (chain flip)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H}
    {M : Set ℂ → VonNeumannAlgebra H} {A B D E F : Set ℂ}

theorem Trapped.bound (h : Trapped D E F A B) (v : Vacuum x) (w : Seamless M)
    (ha : IsOpen A) (hb : IsOpen B) (hc : Bornology.IsBounded A)
    (he : IsOpen E) (hf : IsOpen F) (he' : Bornology.IsBounded E) (hf' : Bornology.IsBounded F)
    (hs : Cell.Seam M (frontier E)) (hd : D ⊆ E) :
    Slice.arm M x A B ≤ chargeAt x (M D) (M E) (M (F \ closure E)) := by
  let T := (A ∩ B) ∩ (F \ closure E)
  have ht : IsOpen T := (ha.inter hb).inter (hf.sdiff isClosed_closure)
  have hu : Bornology.IsBounded T := hc.subset (inter_subset_left.trans inter_subset_left)
  have hi : B \ closure A ⊆ F \ closure E := by
    intro z hz
    have hn : z ∉ closure E := fun h' =>
      hz.2 (closure_mono h.minus (hb.inter_closure ⟨hz.1,h'⟩))
    exact ⟨(h.upper (.inr hz.1)).resolve_left (fun h => hn (subset_closure h)),hn⟩
  refine between v (w.planar.matrix T ht hu)
    (w.planar.matrix _ (hb.sdiff isClosed_closure) (hf'.subset (hi.trans sdiff_subset)))
    (w.planar.isotone hd) (w.planar.locality (disjoint_left.mpr fun _ h h' => h'.2 (subset_closure h)))
    (w.planar.locality (disjoint_left.mpr fun _ h h' => h'.2 (subset_closure h.1)))
    (w.planar.isotone inter_subset_right) (w.planar.isotone hi)
    (join_le.mpr ⟨w.planar.isotone h.lower,w.planar.isotone inter_subset_left⟩) ?_
  refine (hs.remove ha hc).le.trans ((w.planar.isotone ?_).trans (w.union_le he ht he' hu))
  intro z hz
  by_cases h₁ : z ∈ E
  · exact .inl h₁
  have h₂ : z ∈ B := by_contra fun hy => h₁ (h.plus ⟨hz.1,hy⟩)
  exact .inr ⟨⟨hz.1,h₂⟩,(h.upper (.inr h₂)).resolve_left h₁,
    fun h' => hz.2 ⟨h',fun he => h₁ (interior_subset he)⟩⟩

open Bow.Fan (Sweep Wide Chart)
open Latitude (widths)

variable {C β h r b U θ : ℝ} {g : Chart} {X Y : ℝ → Set ℂ}

theorem last_seam (w : Seamless M) (hp : 0 < g.radius r) (hb : 0 < b)
    (hu : 0 ≤ U) : Cell.Seam M (frontier (last g r b U)) := by
  refine Cell.rim_union w (Cell.disk w _ (size_pos hp b))
    (Cell.rim_inter w (Cell.disk w _ hp) (Cell.disk w _ ?_))
  positivity

theorem clipped (v : Vacuum x) (w : Seamless M)
    (s : Sweep C β X Y g) (k : Wide θ g)
    (hC : 0 < C) (hβ : 0 < β) (hc : C*β ≤ 1/100) (hw : 0 < h)
    (hr : r ∈ widths) :
    Slice.arm M x (Edge.cut C h g X r) (Edge.cut C h g Y r) ≤
      chargeAt x (M (first g r (aperture C β) (h/8))) (M (last g r (aperture C β) (h/8)))
        (M (probe g r (aperture C β) (h/8))) := by
  have ht := sites s k hr
  have hb : 0 < aperture C β := by unfold aperture; positivity
  have ha : Bornology.IsBounded (Edge.cut C h g X r) :=
    ((isBounded_ball.subset (s.left.bounded r hr)).union
      (show Bornology.IsBounded (g.disk r) from isBounded_ball)).subset (by
        simp only [Edge.cut,Edge.clip,Edge.trim,subset_def,mem_union,mem_inter_iff,Set.mem_sdiff]
        tauto)
  exact ((band s k hC hβ hc hw hr).trapped ht hb).bound v w
    (Edge.cut_open s.left hr) (Edge.cut_open s.right hr) ha (last_open _ _ _ _)
    isOpen_ball (last_bounded _ _ _ _) isBounded_ball
    (last_seam w ht.pos hb (by positivity)) inter_subset_right

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
