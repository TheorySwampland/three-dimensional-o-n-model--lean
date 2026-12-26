module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark.Split

/-! The finite path measures are carried by the compact cube of times. Working on
that cube permits integration of arbitrary polynomials of the occupation variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark

open Finset MeasureTheory Filter
open Fat
open scoped Classical ENNReal Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {V : Type} [Fintype V] {m : ℕ}

/-- The clock of a path records the time spent at each vertex of the torus. -/
abbrev Clock (m : ℕ) := ↥(Set.Icc (0 : DyadicTorus m → ℝ) 1)

def clip (t : DyadicTorus m → ℝ) : Clock m :=
  ⟨fun x => max 0 (min 1 (t x)), fun _ => le_max_left _ _,
    fun _ => max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_clip (m : ℕ) : Continuous (clip (m := m)) :=
  Continuous.subtype_mk (by fun_prop) _

theorem clip_ae (h : Threshold.BoundaryState β ν) (i j : Fin N) (m : ℕ) (y : Site) :
    ∀ᵐ t ∂base h i j m y, (clip t).val = t := by
  filter_upwards [base_nonneg h i j m y, base_le h i j m y] with t h₁ h₂
  exact funext fun x => (congrArg (max 0) (min_eq_right (h₂ x))).trans (max_eq_right (h₁ x))

/-- The time at a lattice site. -/
def time (s : Site) (t : Clock m) := t.val (dyadicProjection m s)

theorem time_nonneg (s : Site) (t : Clock m) : 0 ≤ time s t := t.2.1 _

theorem continuous_time (s : Site) : Continuous (time (m := m) s) :=
  (continuous_apply _).comp continuous_subtypeVal

/-- A finite family of lattice weights with rooted measures on clocks. -/
structure Board (m : ℕ) where
  sites : Finset Site
  kernel : Site → Measure (Clock m)
  finite : ∀ y, IsFiniteMeasure (kernel y)
  cost : Cell → Site → ℝ
  nonneg : ∀ x y, 0 ≤ cost x y

attribute [instance] Board.finite

/-- A fine cell on a lattice of spacing 1/R, in the units of the double label. -/
def cost (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R g : ℕ)
    (x : Cell) (y : Site) : ℝ :=
  bump g x (Tensor.point R y) / (R : ℝ) ^ 3 / double i j ν R

/-- The board of the given periodic lattice and mesh. -/
def board (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (D R m g : ℕ) : Board m where
  sites := box ((4 * D + 1) * R)
  kernel y := (base h i j m y).map clip
  finite y := by
    have := base_finite h hij m y
    infer_instance
  cost := cost i j ν R g
  nonneg x y := div_nonneg (div_nonneg (bump_nonneg _ _ _) (by positivity))
    ((Growth.profile h hij).double_pos R).le

variable (B : Board m)

/-- The normalized occupation in one cell. -/
def Board.spent (x : Cell) (t : Clock m) : ℝ := ∑ s ∈ B.sites, B.cost x s * time s t

theorem Board.spent_nonneg (x : Cell) (t : Clock m) : 0 ≤ B.spent x t :=
  sum_nonneg fun s _ => mul_nonneg (B.nonneg x s) (time_nonneg _ _)

theorem Board.continuous_spent (x : Cell) : Continuous (B.spent x) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_time _)

theorem board_load [Nontrivial V] (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (D R m g : ℕ) (e : V ≃ Fin (Fintype.card V)) (x : V → Site) (r : V) :
    ∑ σ ∈ cycles V, Circle.load h i j m (x ∘ e.symm) (e.permCongr σ) =
      ∫ t, ∏ v ∈ univ.erase r, time (x v) t ∂(board h hij D R m g).kernel (x r) := by
  rw [load_root h hij m e x r]
  have hc : Continuous (fun t : Clock m => ∏ v ∈ univ.erase r, time (x v) t) :=
    continuous_finsetProd _ fun _ _ => continuous_time _
  dsimp only [board]
  rw [integral_map (continuous_clip m).measurable.aemeasurable hc.aestronglyMeasurable]
  exact integral_congr_ae ((clip_ae h i j m (x r)).mono fun _ ht => prod_congr rfl fun _ _ => by
    rw [time, ht])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark
end
