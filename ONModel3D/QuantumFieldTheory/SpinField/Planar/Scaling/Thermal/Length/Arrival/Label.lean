module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Limit

/-! Average the two negative labels independently over the intact
window. The first entrance is common to every label pair, even for
two coincident labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival

open MeasureTheory NonGaussian.Bridge NonGaussian.Bridge.Sector
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Graph I E)
  {q : I → ℝ} {a b : I} {A B : I → Prop}

def four (a b x y : I) (r : I → ℝ) : ℝ :=
  residual G r (Pi.single b 1 + Pi.single a 1) (Pi.single x 1 + Pi.single y 1)

theorem four_continuous (a b x y : I) : Continuous (four G a b x y) :=
  continuous_residual G _ _

theorem four_nonneg (a b x y : I) (r : I → ℝ) : 0 ≤ four G a b x y r :=
  residual_nonneg G _ _ _

theorem four_rejoin (hq : 0 ≤ q) {x y : I} (hx : A x) (hy : A y) :
    enter G q a A (fun j r => ENNReal.ofReal (four G j b x y r)) =
      ENNReal.ofReal (four G a b x y q) := by
  refine rejoin G hq _ _ fun i hi => ?_
  by_cases ex : i = x
  · exact ex.symm ▸ hx
  by_cases ey : i = y
  · exact ey.symm ▸ hy
  exact (hi (by simp [Pi.single_eq_of_ne ex,Pi.single_eq_of_ne ey])).elim

def average (S : Finset α) (F : α → I) (a b : I) (r : I → ℝ) : ℝ :=
  ((S.card : ℝ)^2)⁻¹ * ∑ x ∈ S, ∑ y ∈ S, four G a b (F x) (F y) r

theorem average_continuous (S : Finset α) (F : α → I) (a b : I) :
    Continuous (average G S F a b) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun _ _ => four_continuous G _ _ _ _)

theorem average_nonneg (S : Finset α) (F : α → I) (a b : I) (r : I → ℝ) :
    0 ≤ average G S F a b r :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => four_nonneg G _ _ _ _ _)

private theorem ofReal_average (S : Finset α) (F : α → I) (a b : I) (r : I → ℝ) :
    ENNReal.ofReal (average G S F a b r) = ENNReal.ofReal ((S.card : ℝ)^2)⁻¹ *
      ∑ x ∈ S, ∑ y ∈ S, ENNReal.ofReal (four G a b (F x) (F y) r) := by
  rw [average,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => four_nonneg G _ _ _ _ _)]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => four_nonneg G _ _ _ _ _)]

theorem average_rejoin (hq : 0 ≤ q) {S : Finset α} {F : α → I} (hf : ∀ x ∈ S, A (F x)) :
    enter G q a A (fun j r => ENNReal.ofReal (average G S F j b r)) =
      ENNReal.ofReal (average G S F a b q) := by
  let T (x y : α) (j : I) (r : I → ℝ) := ENNReal.ofReal (four G j b (F x) (F y) r)
  have ht (x y : α) (j : I) : Measurable (T x y j) :=
    (four_continuous G _ _ _ _).measurable.ennreal_ofReal
  have hs (x : α) (j : I) : Measurable (fun r => ∑ y ∈ S, T x y j r) :=
    Finset.measurable_sum S fun y _ => ht x y j
  have hu (j : I) : Measurable (fun r => ∑ x ∈ S, ∑ y ∈ S, T x y j r) :=
    Finset.measurable_sum S fun x _ => hs x j
  simp_rw [ofReal_average]
  rw [enter_mul G _ hu, enter_sum G S (F := fun x j r => ∑ y ∈ S, T x y j r) hs]
  apply congrArg (_ * ·)
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [enter_sum G S (ht x)]
  exact Finset.sum_congr rfl fun y hy => four_rejoin G hq (hf x hx) (hf y hy)

theorem four_le_free {β : ℝ} (hb : 0 ≤ β) {Λ : Finset Site} (a b x y : ↥Λ) :
    four (freeGraph hb Λ) a b x y 1 ≤
      fourPoint (XY.freeState β) a.val b.val x.val y.val := by
  have h := XY.readings_le_free_cluster hb le_rfl (Finset.Subset.refl Λ)
    eventually_subset_box (XY.freeState_cluster β)
    (XY.evaluation a * XY.evaluation b / (XY.evaluation x * XY.evaluation y)) 1
  rw [XY.readings_charge_one,XY.readings_charge_one,← freeGraph_fourier hb,
    ← fourPoint_eq_moment _ a b x y] at h
  rw [four, residual_one,XY.Current.monomial_mul,XY.Current.monomial_mul]
  simpa only [XY.Current.monomial_single,pow_one,mul_comm (XY.evaluation b)] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival
