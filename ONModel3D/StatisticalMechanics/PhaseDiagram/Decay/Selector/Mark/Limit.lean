module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark.Expand

/-! The joint moments on the finite graph converge to the sums over the permutations
with one cycle. All marked windows are fixed during the graph and lattice limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark

open Finset MeasureTheory Filter
open Fat
open scoped Classical ENNReal Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {V : Type} [Fintype V] {D g b g₀ k : ℕ}
  {α : ℝ} {H : ℕ → ℝ} {U : Finset Cell} {L : Filter (ℕ × ℕ)}

/-- Masses indexed by the mesh, the mark type and the assignment of cells. -/
abbrev Masses := ℕ → ∀ (V : Type) [Fintype V], (V → Cell) → Equiv.Perm V → ℝ

/-- Lattice and mesh limits are separate. Here the mesh is fixed and the graph has
radius `a.1` and torus exponent `a.2`. -/
def Converges (h : Threshold.BoundaryState β ν) (i j : Fin N) (D : ℕ) (L : Filter (ℕ × ℕ))
    (M : Masses) : Prop :=
  ∀ g (V : Type) [Fintype V] (z : V → Cell) (σ : Equiv.Perm V), (∀ v, z v ∈ cube D g) →
    (∀ v, σ v ≠ v) → Tendsto (fun a => Duration.cellMass h i j D a.1 a.2 g V (Fintype.equivFin V) z σ)
      L (𝓝 (M g V z σ))

variable {h : Threshold.BoundaryState β ν} {M : Masses}

theorem Converges.cycle [Nontrivial V] (hc : Converges h i j D L M) (hij : i ≠ j)
    {z : V → Cell} (hz : ∀ v, z v ∈ cube D g) (r : V) :
    Tendsto (fun a => (board h hij D a.1 a.2 g).cycle r z) L (𝓝 (circle (M g V) z)) := by
  have h1 := tendsto_finsetSum (cycles V) fun σ hσ => hc g V z σ hz (wheel_one hσ).2
  exact h1.congr fun a => cell_cycle h hij D a.1 a.2 g (Fintype.equivFin V) z r

/-- The reading of the marked circles for a mesh and all of its levels. -/
def reading (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hα : 0 < α)
    (D g₀ : ℕ) (U : Finset Cell) (k : ℕ) (t : Run) (a : ℕ × ℕ) : Law.Reading k :=
  (board h hij D a.1 a.2 t.g).read hα t.g (t.level k) (t.cells k g₀ U)

def Board.total {m : ℕ} (B : Board m) (α : ℝ) (g : ℕ) (q : Fin k → ℕ)
    (P : Finset Cell) (w w' : Tag k) : ℝ :=
  ∑ x ∈ P, ∑ x' ∈ P,
  ∑ z ∈ spots g (fun v => q (w.scale v)) w.root x,
  ∑ z' ∈ spots g (fun v => q (w'.scale v)) w'.root x',
    paces α q w.scale w.root w'.scale w'.root *
      B.cycle (.inr w'.root) (Sum.elim z fun v => mirror (z' v))

theorem Board.moment_eq {m : ℕ} (B : Board m) (hα : 0 < α) (g : ℕ)
    (q : Fin k → ℕ) (P : Finset Cell) (hk : 0 < k) (d d' : Fin k →₀ ℕ) :
    (B.read hα g q P).moment d d' = B.total α g q P (Law.tag hk d) (Law.tag hk d') := by
  rw [Board.total]
  have h1 := (B.integral_joint P (F := fun p => Law.powers d (B.times α g q id p.2.1 p.1) *
    Law.powers d' (B.times α g q mirror p.2.2 p.1)) fun x x' =>
      (B.continuous_powers _ _ _ _ x d).mul (B.continuous_powers _ _ _ _ x' d')).2
  refine h1.trans (sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_)
  simpa only [record_tag] using B.expand (Law.tag hk d) (Law.tag hk d') α g q x x'

theorem Converges.total {T : Soup α H D b} (hc : Converges h i j D L T.mass) (hij : i ≠ j)
    (hb : b ≤ g₀) (hU : U ⊆ half D b g₀) (t : Run) (ht : g₀ ≤ t.a) (hg : g₀ ≤ t.g)
    (w w' : Tag k) :
    Tendsto (fun a => (board h hij D a.1 a.2 t.g).total α t.g (t.level k) (t.cells k g₀ U) w w')
      L (𝓝 (complete T g₀ U w w' t)) := by
  have hnt : Nontrivial (w.Mark ⊕ w'.Mark) := ⟨.inl w.root, .inr w'.root, by simp⟩
  have h1 (x) (hx : x ∈ t.cells k g₀ U) (w : Tag k) (z)
      (hz : z ∈ spots t.g (fun v => t.level k (w.scale v)) w.root x) (v) :
      z v ∈ cube D t.g :=
    (mem_filter.mp (tube_half hb hg (ht.trans (t.interval (w.scale v)).1) hU
      (t.cells_sub _ _ _ hx) (spots_tube hz v))).1
  unfold Board.total complete
  refine tendsto_finsetSum _ fun x hx => tendsto_finsetSum _ fun x' hx' =>
    tendsto_finsetSum _ fun z hz => tendsto_finsetSum _ fun z' hz' =>
      Tendsto.const_mul _ (hc.cycle hij (z := Sum.elim z fun v => mirror (z' v)) ?_ (.inr w'.root))
  rintro (v | v)
  exacts [h1 x hx w z hz v, mirror_cube (h1 x' hx' w' z' hz' v)]

theorem Converges.moment {T : Soup α H D b} (hc : Converges h i j D L T.mass) (hij : i ≠ j)
    (hb : b ≤ g₀) (hU : U ⊆ half D b g₀) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ t in refineLimit, ∀ d d', Tendsto (fun a =>
      (reading h hij T.pos D g₀ U k t a).moment d d') L (𝓝 (Law.entry T g₀ U hk t d d')) := by
  filter_upwards [tendsto_first.eventually (eventually_ge_atTop g₀),
    tendsto_mesh.eventually (eventually_ge_atTop g₀)] with t ht hg d d'
  exact (hc.total hij hb hU t ht hg (Law.tag hk d) (Law.tag hk d')).congr fun a =>
    (Board.moment_eq (board h hij D a.1 a.2 t.g) T.pos t.g (t.level k) (t.cells k g₀ U) hk d d').symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark
end
