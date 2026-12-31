module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Slice
import Mathlib.Tactic.Linarith

/-! Shrinking the surrounding window while the double cap grows
gives the three exactness tests on the same full-measure set.
The surrounding window may be transported by a rotation. -/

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

structure Sleeve (W : ℝ → Set ℂ) : Prop where
  opened : ∀ r ∈ widths, IsOpen (W r)
  inner : ∀ r ∈ widths, ball 0 (5/2) ⊆ W r
  outer : ∀ r ∈ widths, W r ⊆ ball 0 4
  circles : ∀ r ∈ widths, Circles (frontier (W r))
  strict : ∀ r ∈ widths, ∀ s ∈ widths, r < s → closure (W s) ⊆ W r

structure ExactWindow (M : Set ℂ → VonNeumannAlgebra H) (u : ℝ) (A E : Set ℂ) : Prop where
  inside : InteriorExact M (envelope u) E
  outside : ExteriorExact M (envelope u) A
  annulus : ExteriorExact M (envelope u) (A \ closure E)

theorem gap_strict {A B E F : Set ℂ}
    (h : closure B ⊆ A) (he : IsOpen F) (hf : closure E ⊆ F) :
    closure (B \ closure F) ⊆ A \ closure E := by
  have hu : closure (B \ closure F) ⊆ Fᶜ :=
    closure_minimal (fun _ hz ha => hz.2 (subset_closure ha)) he.isClosed_compl
  exact fun _ hz => ⟨h (closure_mono sdiff_subset hz),fun hw => hu hz (hf hw)⟩

theorem gap_point {A E : Set ℂ} (ha : ball 0 (5/2) ⊆ A) (he : E ⊆ ball 0 2) :
    (A \ closure E).Nonempty := by
  refine ⟨(9/4:ℂ),ha (mem_ball_zero_iff.mpr ?_),?_⟩
  · norm_num
  intro hz
  have hn := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall (closure_mono he hz))
  norm_num at hn

variable [TopologicalSpace.SeparableSpace H]

theorem almost_dual (h : Lower.Source G τ V)
    (hb : ∀ r ∈ widths, Bornology.IsBounded (D r))
    (ho : ∀ r ∈ widths, IsOpen (D r)) (hn : ∀ r ∈ widths, (D r).Nonempty)
    (hl : ∀ r ∈ widths, ∀ s ∈ widths, r < s → closure (D s) ⊆ D r) :
    ∀ᵐ r : ℝ, r ∈ widths →
      (planeNet G.net (closure (D r))ᶜ).commutant = planeNet G.net (D r) := by
  have he := Dual.countable_exception (D := fun r => D (-r))
    (I := {r | -r ∈ widths}) h (fun _ hr => hb _ hr) (fun _ hr => ho _ hr)
    (fun _ hr => hn _ hr) (fun _ hr _ hs h => hl _ hs _ hr (neg_lt_neg h))
  rw [ae_iff]
  refine ((he.image Neg.neg).mono ?_).measure_zero _
  intro r hr
  change ¬(_ → _) at hr
  obtain ⟨hr,hn⟩ := not_imp.mp hr
  exact ⟨-r,by simpa only [neg_neg,mem_ofPred_eq] using And.intro hr hn,neg_neg _⟩

theorem almost_window (h : Lower.Source G τ V) (hd : Dilates G) (ht : θ ∈ belt)
    (hp : p.Safe) (hq : q.Safe) (w : Sleeve W) :
    ∀ᵐ r : ℝ, r ∈ widths → ExactWindow (Table.net G (θ,r)) (radius (θ,r))
      (W r) (p.pair q θ r) := by
  let A (r : ℝ) := envelope (radius (θ,r))
  let E := p.pair q θ
  have hg := fun r hr => Aim.pair_geometry hp hq ht (r := r) hr
  have hk (r) (hr : r ∈ widths) := ratio_mem (z := (θ,r)) ⟨ht,hr⟩
  have hu (r) (hr : r ∈ widths) : ball 0 4 ⊆ A r := ball_subset_ball (Cell.chart_large (hk r hr)).le
  have hi (r) (hr : r ∈ widths) : ball 0 (5/2) ⊆ A r :=
    (w.inner r hr).trans ((w.outer r hr).trans (hu r hr))
  have hl := almost_dual (D := fun r => A r \ closure (E r)) h
    (fun _ _ => isBounded_ball.subset sdiff_subset)
    (fun _ _ => isOpen_ball.sdiff isClosed_closure)
    (fun r hr => gap_point (hi r hr) (hg r hr).2.1)
    (fun r hr s hs hrs => gap_strict (Cell.chart_strict (Cell.strict_ratio ht hr hs hrs))
      (hg s hs).1 (Aim.pair_grow hp hq ht hr hs hrs))
  have hb := almost_dual (D := W) h (fun r hr => isBounded_ball.subset (w.outer r hr))
    w.opened (fun r hr => ⟨0,w.inner r hr (mem_ball_self (by norm_num))⟩) w.strict
  have hc := almost_dual (D := fun r => W r \ closure (E r)) h
    (fun r hr => isBounded_ball.subset (sdiff_subset.trans (w.outer r hr)))
    (fun r hr => (w.opened r hr).sdiff isClosed_closure)
    (fun r hr => gap_point (w.inner r hr) (hg r hr).2.1)
    (fun r hr s hs hrs => gap_strict (w.strict r hr s hs hrs) (hg s hs).1
      (Aim.pair_grow hp hq ht hr hs hrs))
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
