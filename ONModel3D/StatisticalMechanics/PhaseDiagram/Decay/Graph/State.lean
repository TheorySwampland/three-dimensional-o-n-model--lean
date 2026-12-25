module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Limit

/-! The quantities of `Graph.Definition` for a boundary state, as limits of the same
quantities on the dyadic tori. Closed inequalities between them pass to the state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.State

open MeasureTheory Filter
open Duration (Window windowed push push_nonneg tendsto_table)
open Threshold (BoundaryState)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The two-point function of two windows. -/
def two (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (f g : Window) : ℝ :=
  windowed i j ν {f} {g}

/-- The deficit `S p f g`. -/
def deficit (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (p f g : Window) : ℝ :=
  two i j ν p f * two i j ν p g - windowed i j ν {p, p} {f, g} / 2

/-- The mass of positive labels `P` with all negative labels in `W`. -/
def mass (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (W : Window)
    (P : Multiset Window) : ℝ :=
  windowed i j ν P (Multiset.replicate P.card W) / P.card.factorial

/-- The mass of `k` arms from `p` to `h`. -/
def arm (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (p : Window) (k : ℕ)
    (h : Window) : ℝ :=
  mass i j ν h (Multiset.replicate k p)

/-- The share of one end of `k` arms moved from `W` to `q`. -/
def share (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (p : Window) (k : ℕ)
    (W q : Window) : ℝ :=
  windowed i j ν (Multiset.replicate k p) (q ::ₘ Multiset.replicate (k - 1) W) /
    windowed i j ν (Multiset.replicate k p) (Multiset.replicate k W)

/-- The image of a window on the torus of side `2 ^ (n + 2)`. -/
abbrev image (n : ℕ) (w : Window) : DyadicTorus n → ℝ := push (dyadicProjection n) w

theorem two_limit (h : BoundaryState β ν) (f g : Window) :
    Tendsto (fun n => Graph.two Prod.fst (torusTarget (dyadicProjection n)) (fun _ => β) i j
      (image n f) (image n g)) atTop (𝓝 (two i j ν f g)) := by
  simpa only [Graph.two, two, Multiset.map_singleton] using
    tendsto_table (i := i) (j := j) h {f} {g}

theorem deficit_limit (h : BoundaryState β ν) (p f g : Window) :
    Tendsto (fun n => Graph.deficit Prod.fst (torusTarget (dyadicProjection n)) (fun _ => β) i j
      (image n p) (image n f) (image n g)) atTop (𝓝 (deficit i j ν p f g)) := by
  have ht := tendsto_table (i := i) (j := j) h {p, p} {f, g}
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at ht
  exact ((two_limit h p f).mul (two_limit h p g)).sub (ht.div_const 2)

theorem mass_limit (h : BoundaryState β ν) (W : Window) (P : Multiset Window) :
    Tendsto (fun n => Graph.mass Prod.fst (torusTarget (dyadicProjection n)) (fun _ => β) i j
      (image n W) (P.map (image n))) atTop (𝓝 (mass i j ν W P)) := by
  have ht := tendsto_table (i := i) (j := j) h P (Multiset.replicate P.card W)
  simp only [Multiset.map_replicate] at ht
  simpa only [Graph.mass, mass, Multiset.card_map] using ht.div_const (P.card.factorial : ℝ)

theorem arm_limit (h : BoundaryState β ν) (p : Window) (k : ℕ) (q : Window) :
    Tendsto (fun n => Graph.arm Prod.fst (torusTarget (dyadicProjection n)) (fun _ => β) i j
      (image n p) k (image n q)) atTop (𝓝 (arm i j ν p k q)) := by
  simpa only [Graph.arm, arm, Multiset.map_replicate] using
    mass_limit h q (Multiset.replicate k p)

theorem share_limit (h : BoundaryState β ν) (p : Window) (k : ℕ) (W q : Window)
    (hA : 0 < arm i j ν p k W) :
    Tendsto (fun n => Graph.share Prod.fst (torusTarget (dyadicProjection n)) (fun _ => β) i j
      (image n p) k (image n W) (image n q)) atTop (𝓝 (share i j ν p k W q)) := by
  have h1 := tendsto_table (i := i) (j := j) h (Multiset.replicate k p)
    (q ::ₘ Multiset.replicate (k - 1) W)
  have h2 := tendsto_table (i := i) (j := j) h (Multiset.replicate k p) (Multiset.replicate k W)
  simp only [Multiset.map_replicate, Multiset.map_cons] at h1 h2
  refine h1.div h2 fun h0 => hA.ne' ?_
  simp only [arm, mass, Multiset.card_replicate, h0, zero_div]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.State
end
