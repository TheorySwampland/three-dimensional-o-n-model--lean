module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Sleeve
import Mathlib.Tactic.Linarith

/-! The same window argument works for intersections. Each new
cut grows strictly through its closure, even at a touching point. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Set Metric Filter MeasureTheory
open Loop.Time
open Loop.Ratio (radius)
open Refined.Latitude (belt widths)
open Refined.Cell (envelope InteriorExact ExteriorExact Dilates)
open Refined.Transverse (Circles)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index} {M : Set ℂ → VonNeumannAlgebra H}
    {D W E : ℝ → Set ℂ} {θ r s : ℝ} {p q : Aim}


def combine (i : Bool) (p q : Aim) (θ r : ℝ) :=
  if i then p.pair q θ r else p.cut θ r ∩ q.cut θ r

theorem geometry (i : Bool) (hp : p.Safe) (hq : q.Safe) (ht : θ ∈ belt) (hr : r ∈ widths) :
    IsOpen (combine i p q θ r) ∧ combine i p q θ r ⊆ ball 0 2 ∧
      Circles (frontier (combine i p q θ r)) := by
  cases i
  · change IsOpen (p.cut θ r ∩ q.cut θ r) ∧ p.cut θ r ∩ q.cut θ r ⊆ ball 0 2 ∧
      Circles (frontier (p.cut θ r ∩ q.cut θ r))
    refine ⟨?_,inter_subset_left.trans (Aim.within hp ht hr),?_⟩
    · rw [Aim.cut_eq hp ht hr,Aim.cut_eq hq ht hr]
      exact isOpen_ball.inter isOpen_ball
    rw [Aim.cut_eq hp ht hr,Aim.cut_eq hq ht hr]
    exact (Circles.ball _ (mul_pos (Aim.factor_pos hp ht hr) (Latitude.widths_sin hr))).frontier_inter
      (Circles.ball _ (mul_pos (Aim.factor_pos hq ht hr) (Latitude.widths_sin hr)))
  exact Aim.pair_geometry hp hq ht hr

theorem grow (i : Bool) (hp : p.Safe) (hq : q.Safe) (ht : θ ∈ belt)
    (hr : r ∈ widths) (hs : s ∈ widths) (hrs : r < s) :
    closure (combine i p q θ r) ⊆ combine i p q θ s := by
  cases i
  · exact subset_inter ((closure_mono inter_subset_left).trans (Aim.grow hp ht hr hs hrs))
      ((closure_mono inter_subset_right).trans (Aim.grow hq ht hr hs hrs))
  exact Aim.pair_grow hp hq ht hr hs hrs

theorem Sleeve.room (w : Sleeve W) (hr : r ∈ widths) : closure (W r) ⊆ ball 0 4 := by
  obtain ⟨s,hs,h⟩ := exists_between hr.1
  have hs' : s ∈ widths := ⟨hs,h.trans hr.2⟩
  exact (w.strict s hs' r hr h).trans (w.outer _ hs')

variable [TopologicalSpace.SeparableSpace H]

theorem joint_window (i : Bool) (h : Lower.Source G τ V) (hd : Dilates G) (ht : θ ∈ belt)
    (hp : p.Safe) (hq : q.Safe) (w : Sleeve W) :
    ∀ᵐ r : ℝ, r ∈ widths → ExactWindow (Table.net G (θ,r)) (radius (θ,r))
      (W r) (combine i p q θ r) := by
  let A (r : ℝ) := envelope (radius (θ,r))
  let E := combine i p q θ
  have hg := fun r hr => geometry i hp hq ht (r := r) hr
  have hk (r) (hr : r ∈ widths) := ratio_mem (z := (θ,r)) ⟨ht,hr⟩
  have hu (r) (hr : r ∈ widths) : ball 0 4 ⊆ A r := ball_subset_ball (Cell.chart_large (hk r hr)).le
  have hi (r) (hr : r ∈ widths) : ball 0 (5/2) ⊆ A r :=
    (w.inner r hr).trans ((w.outer r hr).trans (hu r hr))
  have hl := almost_dual (D := fun r => A r \ closure (E r)) h
    (fun _ _ => isBounded_ball.subset sdiff_subset)
    (fun _ _ => isOpen_ball.sdiff isClosed_closure)
    (fun r hr => gap_point (hi r hr) (hg r hr).2.1)
    (fun r hr s hs hrs => gap_strict (Cell.chart_strict (Cell.strict_ratio ht hr hs hrs))
      (hg s hs).1 (grow i hp hq ht hr hs hrs))
  have hb := almost_dual (D := W) h (fun r hr => isBounded_ball.subset (w.outer r hr))
    w.opened (fun r hr => ⟨0,w.inner r hr (mem_ball_self (by norm_num))⟩) w.strict
  have hc := almost_dual (D := fun r => W r \ closure (E r)) h
    (fun r hr => isBounded_ball.subset (sdiff_subset.trans (w.outer r hr)))
    (fun r hr => (w.opened r hr).sdiff isClosed_closure)
    (fun r hr => gap_point (w.inner r hr) (hg r hr).2.1)
    (fun r hr s hs hrs => gap_strict (w.strict r hr s hs hrs) (hg s hs).1
      (grow i hp hq ht hr hs hrs))
  filter_upwards [hl,hb,hc] with r hl hb hc hr
  have hs := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
  have m : Seamless (planeNet G.net) := ⟨h.planar,h.circles⟩
  have hm := Cell.disk m 0 (Cell.chart_pos (hk r hr))
  have he := (w.outer r hr).trans (hu r hr)
  have hw := isBounded_ball.subset (w.outer r hr)
  refine ⟨?_,?_,?_⟩
  · apply (Cell.interior_scaled hs (hd _ hs) isOpen_ball isBounded_ball (hg r hr).1
      (isBounded_ball.subset (hg r hr).2.1)).mpr
    exact Cell.interior_exact m hm (hg r hr).1 ((hg r hr).2.2.seam m isClosed_frontier) (hl hr)
  · apply (Cell.exterior_scaled hs (hd _ hs) isOpen_ball isBounded_ball (w.opened r hr) hw).mpr
    exact Cell.exterior_exact m isOpen_ball hm he (hb hr)
  apply (Cell.exterior_scaled hs (hd _ hs) isOpen_ball isBounded_ball
    ((w.opened r hr).sdiff isClosed_closure) (hw.subset sdiff_subset)).mpr
  exact Cell.exterior_exact m isOpen_ball hm (sdiff_subset.trans he) (hc hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
