module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark.Joint
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law.Limit

/-! The recorded times of the tubes of a pair of roots. The same clock gives all
the variables in the two monomials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark

open Finset MeasureTheory Filter
open Fat
open scoped Classical ENNReal Topology

variable {m k : ℕ} {α : ℝ}

/-- The normalization of time in a tube. -/
def factor (α : ℝ) (a : ℕ) : ℝ := (2 * (a * Real.log 2) * width a ^ 2)⁻¹ / α

theorem factor_nonneg (hα : 0 < α) (a : ℕ) : 0 ≤ factor α a := by
  have := Real.log_pos one_lt_two
  rw [factor]
  positivity

theorem factor_eq {V : Type} (α : ℝ) (q : Fin k → ℕ) (s : V → Fin k) (v : V) :
    factor α (q (s v)) = pace α q s v := by rw [factor, pace, norm_eq]

variable (B : Board m)

/-- The times at a mark, using either the given cells or their mirror images. -/
def Board.times (α : ℝ) (g : ℕ) (q : Fin k → ℕ) (σ : Cell → Cell) (x : Cell)
    (t : Clock m) (i : Fin k) : ℝ := factor α (q i) * ∑ z ∈ tube g (q i) x, B.spent (σ z) t

theorem Board.times_nonneg (hα : 0 < α) (g : ℕ) (q : Fin k → ℕ) (σ : Cell → Cell) (x : Cell)
    (t : Clock m) (i : Fin k) : 0 ≤ B.times α g q σ x t i :=
  mul_nonneg (factor_nonneg hα _) (sum_nonneg fun _ _ => B.spent_nonneg _ _)

theorem Board.continuous_times (α : ℝ) (g : ℕ) (q : Fin k → ℕ) (σ : Cell → Cell) (x : Cell) (i : Fin k) :
    Continuous fun t => B.times α g q σ x t i :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => B.continuous_spent _)

theorem Board.continuous_powers (α : ℝ) (g : ℕ) (q : Fin k → ℕ) (σ : Cell → Cell) (x : Cell)
    (d : Fin k →₀ ℕ) : Continuous fun t => Law.powers d (B.times α g q σ x t) :=
  continuous_finsetProd _ fun _ _ => (B.continuous_times _ _ _ _ _ _).pow _

/-- The finite law of the tube times. -/
def Board.read (hα : 0 < α) (g : ℕ) (q : Fin k → ℕ) (P : Finset Cell) : Law.Reading k where
  Space := Record m
  law := B.joint P
  left p := B.times α g q id p.2.1 p.1
  right p := B.times α g q mirror p.2.2 p.1
  meas i := ⟨measurable_from_prod_countable_left fun z =>
    (B.continuous_times _ _ _ _ z.1 i).measurable, measurable_from_prod_countable_left fun z =>
    (B.continuous_times _ _ _ _ z.2 i).measurable⟩
  half := .of_forall fun _ i =>
    ⟨B.times_nonneg hα _ _ _ _ _ i, B.times_nonneg hα _ _ _ _ _ i⟩
  integrable d d' := (B.integral_joint P (F := fun p =>
      Law.powers d (B.times α g q id p.2.1 p.1) * Law.powers d' (B.times α g q mirror p.2.2 p.1))
    fun x x' => (B.continuous_powers _ _ _ _ x d).mul (B.continuous_powers _ _ _ _ x' d')).1

/-- The product of the times of the marks other than the root. -/
def record (w : Tag k) (a : Fin k → ℝ) : ℝ := ∏ v ∈ univ.erase w.root, a (w.scale v)

theorem record_tag (hk : 0 < k) (d : Fin k →₀ ℕ) (a : Fin k → ℝ) :
    record (Law.tag hk d) a = Law.powers d a := by
  let w := Law.tag hk d
  rw [record, ← prod_fiberwise_of_maps_to (g := w.scale) (t := univ) (fun v _ => mem_univ _)]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_congr rfl (g := fun _ => a i) fun v hv => congrArg a (mem_filter.mp hv).2,
    prod_const]
  exact congrArg (a i ^ ·) (Law.tag_fibre hk d i)

theorem Board.record_eq (w : Tag k) (α : ℝ) (g : ℕ) (q : Fin k → ℕ) (σ : Cell → Cell)
    (x : Cell) (t : Clock m) :
    record w (B.times α g q σ x t) =
      ∑ z ∈ spots g (fun v => q (w.scale v)) w.root x,
        (∏ v ∈ univ.erase w.root, pace α q w.scale v) *
          ∏ v ∈ univ.erase w.root, B.spent (σ (z v)) t := by
  rw [record]
  simp only [Board.times, factor_eq α q w.scale, prod_mul_distrib]
  rw [← mul_sum, ← prod_spots _ _ _ _ (fun _ z => B.spent (σ z) t)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark
end
