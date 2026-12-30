module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Closure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Ring.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Use one common chart outside the entire ring. As the normalized
arcs shrink the chart expands strictly, so every open difference
satisfies duality except at countably many ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {z : ℂ} {r : ℝ}
    {ι : Type*}

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Loop.Time Filter
open Physical (thickness hull core Nested)

variable {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index} {κ s : ℝ}

def chartRadius (κ : ℝ) := 4 + κ / 10
def envelope (κ : ℝ) := ball (0:ℂ) (chartRadius κ)

theorem chart_large (hκ : κ ∈ Ioo (1:ℝ) 2) : 4 < chartRadius κ := by
  unfold chartRadius
  linarith only [hκ.1]

theorem chart_pos (hκ : κ ∈ Ioo (1:ℝ) 2) : 0 < chartRadius κ := by
  linarith only [chart_large hκ]

theorem chart_strict (h : s < κ) : closure (envelope s) ⊆ envelope κ := by
  refine closure_ball_subset_closedBall.trans (closedBall_subset_ball ?_)
  unfold chartRadius
  linarith only [h]

theorem hull_small (hκ : κ ∈ Ioo (1:ℝ) 2) : 1 + thickness κ < 2 := by
  linarith only [Physical.core_pos hκ]

theorem hull_inside (hκ : κ ∈ Ioo (1:ℝ) 2) : closure (hull κ) ⊆ envelope κ :=
  closure_ball_subset_closedBall.trans (closedBall_subset_ball
    (by linarith only [chart_large hκ,hull_small hκ]))

theorem room (hκ : κ ∈ Ioo (1:ℝ) 2) (hi : E ⊆ hull κ) :
    (envelope κ \ closure E).Nonempty := by
  refine ⟨3,?_,?_⟩
  · rw [envelope,mem_ball_zero_iff]
    norm_num
    linarith only [chart_large hκ]
  intro he
  have hh := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall
    (closure_mono hi he))
  norm_num at hh
  linarith only [hh,hull_small hκ]

theorem outside_strict {D : ℝ → Set ℂ} (d : Nested D)
    (hs : s ∈ Ioo (1:ℝ) 2) (hκ : κ ∈ Ioo (1:ℝ) 2) (h : s < κ) :
    closure (envelope s \ closure (D s)) ⊆ envelope κ \ closure (D κ) := by
  have hl : closure (envelope s \ closure (D s)) ⊆ (D s)ᶜ :=
    closure_minimal (fun _ hz hd => hz.2 (subset_closure hd)) (d.opened hs).isClosed_compl
  exact fun _ hz => ⟨chart_strict h (closure_mono sdiff_subset hz),
    fun he => hl hz (d.inside hs hκ h he)⟩

variable [TopologicalSpace.SeparableSpace H] {D : ℝ → Set ℂ}

theorem countable_inside (q : Lower.Source G τ V) (d : Nested D)
    (hi : ∀ κ ∈ Ioo (1:ℝ) 2, D κ ⊆ hull κ)
    (hs : ∀ κ ∈ Ioo (1:ℝ) 2, Seam (planeNet G.net) (frontier (D κ))) :
    {κ ∈ Ioo (1:ℝ) 2 | ¬ InteriorExact (planeNet G.net) (envelope κ) (D κ)}.Countable := by
  have hc := Dual.countable_exception (D := fun κ => envelope κ \ closure (D κ))
    (I := Ioo (1:ℝ) 2) q (fun _ _ => isBounded_ball.subset sdiff_subset)
    (fun _ _ => isOpen_ball.sdiff isClosed_closure) (fun κ hκ => room hκ (hi κ hκ))
    (fun _ ha _ hb => outside_strict d ha hb)
  have w : Seamless (planeNet G.net) := ⟨q.planar,q.circles⟩
  refine hc.mono ?_
  rintro κ ⟨hκ,hn⟩
  exact ⟨hκ,fun he => hn (interior_exact w (disk w 0 (chart_pos hκ)) (d.opened hκ) (hs κ hκ) he)⟩

theorem countable_reverse (q : Lower.Source G τ V)
    (hb : ∀ κ ∈ Ioo (1:ℝ) 2, Bornology.IsBounded (D κ))
    (ho : ∀ κ ∈ Ioo (1:ℝ) 2, IsOpen (D κ))
    (hn : ∀ κ ∈ Ioo (1:ℝ) 2, (D κ).Nonempty)
    (hl : ∀ s ∈ Ioo (1:ℝ) 2, ∀ κ ∈ Ioo (1:ℝ) 2, s < κ → closure (D κ) ⊆ D s) :
    {κ ∈ Ioo (1:ℝ) 2 |
      (planeNet G.net (closure (D κ))ᶜ).commutant ≠ planeNet G.net (D κ)}.Countable := by
  have he := Dual.countable_exception (D := fun r => D (-r))
    (I := {r | -r ∈ Ioo (1:ℝ) 2}) q (fun _ hr => hb _ hr) (fun _ hr => ho _ hr)
    (fun _ hr => hn _ hr) (fun _ hr _ hs h => hl _ hs _ hr (neg_lt_neg h))
  refine (he.image Neg.neg).mono ?_
  intro κ hκ
  exact ⟨-κ,by simpa using hκ,neg_neg _⟩

theorem countable_outside (q : Lower.Source G τ V) (d : Nested D)
    (hi : ∀ κ ∈ Ioo (1:ℝ) 2, D κ ⊆ hull κ)
    (hn : ∀ κ ∈ Ioo (1:ℝ) 2, (D κ).Nonempty) :
    {κ ∈ Ioo (1:ℝ) 2 | ¬ ExteriorExact (planeNet G.net) (envelope κ) (D κ)}.Countable := by
  have hc := countable_reverse (D := D) q (fun _ h => (d.window h).bounded)
    (fun _ h => d.opened h) hn (fun _ hs _ hκ => d.inside hs hκ)
  have w : Seamless (planeNet G.net) := ⟨q.planar,q.circles⟩
  refine hc.mono ?_
  rintro κ ⟨hκ,he⟩
  exact ⟨hκ,fun ht => he (exterior_exact w isOpen_ball (disk w 0 (chart_pos hκ))
    ((hi _ hκ).trans (subset_closure.trans (hull_inside hκ))) ht)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell
