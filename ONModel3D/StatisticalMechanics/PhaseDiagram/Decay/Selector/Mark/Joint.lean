module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark.Seat

/-! A path is rooted at the site in the reflected cell. Weighting it by the occupation
in the other cell gives one finite law for both sets of marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark

open Finset MeasureTheory Filter
open Fat
open scoped Classical ENNReal Topology

variable {m : ℕ} (B : Board m)

/-- The clock and the two cells, the second recorded before reflection. -/
abbrev Record (m : ℕ) := Clock m × Cell × Cell

/-- The weighted rooted path measure for a fixed lattice root and pair of cells. -/
def Board.atom (x x' : Cell) (y : Site) : Measure (Record m) :=
  ((B.kernel y).withDensity fun t => ENNReal.ofReal (B.cost (mirror x') y * B.spent x t)).map
    fun t => (t, x, x')

/-- The joint law on a finite region. -/
def Board.joint (P : Finset Cell) : Measure (Record m) :=
  ∑ x ∈ P, ∑ x' ∈ P, ∑ y ∈ B.sites, B.atom x x' y

theorem Board.integral_atom {F : Record m → ℝ} (hF : ∀ x x', Continuous fun t => F (t, x, x'))
    (x x' : Cell) (y : Site) :
    Integrable F (B.atom x x' y) ∧ ∫ p, F p ∂B.atom x x' y =
      B.cost (mirror x') y * ∫ t, B.spent x t * F (t, x, x') ∂B.kernel y := by
  have hm : Measurable F :=
    measurable_from_prod_countable_left fun z => (hF z.1 z.2).measurable
  have hg : Measurable (fun t : Clock m => (t, x, x')) := measurable_id.prodMk measurable_const
  have hc : Continuous (fun t => B.cost (mirror x') y * B.spent x t) :=
    continuous_const.mul (B.continuous_spent x)
  have hi := hc.integrable_of_hasCompactSupport (μ := B.kernel y) (HasCompactSupport.of_compactSpace _)
  have hf := isFiniteMeasure_withDensity_ofReal hi.2
  rw [Board.atom, integrable_map_measure hm.aestronglyMeasurable hg.aemeasurable,
    integral_map hg.aemeasurable hm.aestronglyMeasurable]
  refine ⟨(hF x x').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun t => by
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (B.nonneg _ _) (B.spent_nonneg _ _)), mul_assoc])

theorem Board.integral_joint (P : Finset Cell) {F : Record m → ℝ}
    (hF : ∀ x x', Continuous fun t => F (t, x, x')) :
    Integrable F (B.joint P) ∧ ∫ p, F p ∂B.joint P =
      ∑ x ∈ P, ∑ x' ∈ P, ∑ y ∈ B.sites, B.cost (mirror x') y *
        ∫ t, B.spent x t * F (t, x, x') ∂B.kernel y := by
  have h1 (x x' : Cell) := (integrable_finsetSum_measure (s := B.sites)).mpr
     fun y _ => (B.integral_atom hF x x' y).1
  have h2 (x : Cell) := (integrable_finsetSum_measure (s := P)).mpr fun x' _ => h1 x x'
  refine ⟨integrable_finsetSum_measure.mpr fun x _ => h2 x, ?_⟩
  rw [Board.joint, integral_finsetSum_measure fun x _ => h2 x]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum_measure fun x' _ => h1 x x']
  refine sum_congr rfl fun x' _ => ?_
  rw [integral_finsetSum_measure fun y _ => (B.integral_atom hF x x' y).1]
  exact sum_congr rfl fun y _ => (B.integral_atom hF x x' y).2

instance Board.joint_finite (P : Finset Cell) : IsFiniteMeasure (B.joint P) :=
  (integrable_const_iff.mp (B.integral_joint P (F := fun _ => (1 : ℝ))
    fun _ _ => continuous_const).1).resolve_left one_ne_zero

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark
end
