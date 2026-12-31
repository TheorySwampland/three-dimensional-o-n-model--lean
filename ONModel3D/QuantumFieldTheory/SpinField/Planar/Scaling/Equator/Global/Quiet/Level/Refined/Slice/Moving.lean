module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slice.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Slice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! For moving windows the exterior inside the chart is strictly decreasing. Duality therefore fails only at countably many radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slice

open Set Metric Filter MeasureTheory
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.PulseWord.Algebra
open Loop.Ratio (radius)
open Latitude (widths belt)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {θ κ s : ℝ} {I : Set ℝ} {X Y : ℝ → Set ℂ} {E : Set ℂ}

open Loop.Time
open Refined.Cell (envelope)
open Refined.Transverse (Circles)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {τ : ℕ → ℝ} {V : Filter Light.Index}

theorem circles (h : Cap.Select.Aligned κ s E) : Circles (frontier E) := by
  obtain ⟨K,hK,_⟩ := h
  exact ⟨K,hK.1,subset_union_right.trans hK.2⟩

theorem Moving.inter (h : Moving I X) (g : Moving I Y) :
    Moving I (fun r => X r ∩ Y r) :=
  ⟨fun r hr => (h.opened r hr).inter (g.opened r hr),
    fun r hr => inter_subset_left.trans (h.small r hr),
    fun r hr s hs hlt _ hz =>
      ⟨h.nested r hr s hs hlt (closure_mono inter_subset_left hz),
        g.nested r hr s hs hlt (closure_mono inter_subset_right hz)⟩⟩

theorem Moving.union (h : Moving I X) (g : Moving I Y) :
    Moving I (fun r => X r ∪ Y r) := by
  refine ⟨fun r hr => (h.opened r hr).union (g.opened r hr),
    fun r hr => union_subset (h.small r hr) (g.small r hr),?_⟩
  intro r hr s hs hlt
  rw [closure_union]
  exact union_subset_union (h.nested r hr s hs hlt) (g.nested r hr s hs hlt)

theorem room (hk : κ ∈ Ioo (1:ℝ) 2) (hi : E ⊆ ball 0 2) :
    (envelope κ \ closure E).Nonempty := by
  refine ⟨3,?_,?_⟩
  · rw [envelope,mem_ball_zero_iff]
    norm_num
    linarith only [Cell.chart_large hk]
  intro he
  have hh := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall (closure_mono hi he))
  norm_num at hh

variable [TopologicalSpace.SeparableSpace H]

theorem Moving.exact (h : Moving I X) (q : Lower.Source G τ V) (hm : Cell.Dilates G)
    (ht : θ ∈ belt) (hi : I ⊆ widths) (hf : ∀ r ∈ I, Circles (frontier (X r))) :
    ∀ᵐ r : ℝ, r ∈ I →
      Cell.InteriorExact (Table.net G (θ,r)) (envelope (radius (θ,r))) (X r) := by
  let D (r : ℝ) := envelope (radius (θ,-r)) \ closure (X (-r))
  let J := {r : ℝ | -r ∈ I}
  have hn (r : ℝ) (hr : r ∈ J) : (D r).Nonempty :=
    room (ratio_mem (z := (θ,-r)) ⟨ht,hi hr⟩) (h.small _ hr)
  have hl (r : ℝ) (hr : r ∈ J) (s : ℝ) (hs : s ∈ J) (hlt : r < s) :
      closure (D r) ⊆ D s := by
    have hb := neg_lt_neg hlt
    have hh : closure (D r) ⊆ (X (-r))ᶜ :=
      closure_minimal (fun _ hz hd => hz.2 (subset_closure hd)) (h.opened _ hr).isClosed_compl
    exact fun _ hz => ⟨Cell.chart_strict (Cell.strict_ratio ht (hi hs) (hi hr) hb)
      (closure_mono sdiff_subset hz),fun he => hh hz (h.nested _ hs _ hr hb he)⟩
  have hc := Dual.countable_exception (D := D) (I := J) q
    (fun _ _ => isBounded_ball.subset sdiff_subset)
    (fun _ _ => isOpen_ball.sdiff isClosed_closure) hn hl
  have w : Seamless (planeNet G.net) := ⟨q.planar,q.circles⟩
  rw [ae_iff]
  refine Set.Countable.measure_zero ?_ volume
  refine (hc.image (fun r => -r)).mono ?_
  intro r hr
  have hp : r ∈ I ∧ ¬ Cell.InteriorExact (Table.net G (θ,r)) (envelope (radius (θ,r))) (X r) :=
    not_imp.mp hr
  have hz : (θ,r) ∈ Loop.patch := ⟨ht,hi hp.1⟩
  have hs := orbit_pos hz
  refine ⟨-r,⟨show - -r ∈ I by rw [neg_neg]; exact hp.1,?_⟩,neg_neg r⟩
  dsimp only [D]
  rw [neg_neg]
  intro he
  apply hp.2
  apply (Cell.interior_scaled hs (hm _ hs) isOpen_ball isBounded_ball (h.opened r hp.1)
    (isBounded_ball.subset (h.small r hp.1))).mpr
  exact Cell.interior_exact w (Cell.disk w 0 (Cell.chart_pos (ratio_mem hz)))
    (h.opened r hp.1) ((hf r hp.1).seam w isClosed_frontier) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slice
