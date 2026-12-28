module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wick.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Polynomial.Word

/-!
# The legs of magnetic windows at a true wall

A coordinate of a window is a combination of characters with one phase. At any
true wall the moment of several legs is at most the aligned moment of the
windows with absolute amplitudes. A single aligned leg is the averaged
magnetization. The transverse kernel between two legs is at most the averaged
two-point function of the free state.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wick

open Finset MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.PhaseDiagram.XY
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (betaChi_pos)
open Stress.Fixed.Construction.WallGate (first last)
open Stress.Fixed.Gap.Screen.Dose (K_eq K_le_free)
open Stiffness.Slab (act kernel)
open FixedCenter.Large.Wick (matching matching_empty matching_eq matching_insert)
open FixedCenter.Large.Plane (re_points im_points)
open Magnetic (Tag)
open Magnetic.Signs (leg)
open scoped InnerProductSpace

variable {T : Finset Site} {β : ℝ} {ι : Type} [DecidableEq ι]

/-- The phase which reads one coordinate as a real part. -/
def turn (i : Fin 2) : Circle := if i = 0 then 1 else Circle.exp (-Real.pi / 2)

theorem re_turn (i : Fin 2) (η : ↥T → Spin 2) (y : ↥T) :
    re (points ↥T η y * turn i) = (η y).val i := by
  have hi : i = 0 ∨ i = 1 := by revert i; decide
  rcases hi with rfl | rfl
  · rw [turn, ite_eq_left rfl, mul_one]
    exact re_points η y
  · have h : ((Circle.exp (-Real.pi / 2) : Circle) : ℂ) = -Complex.I := by
      rw [Circle.coe_exp]
      push_cast
      exact Complex.exp_neg_pi_div_two_mul_I
    rw [turn, ite_eq_right (by decide), re, Circle.coe_mul, h, mul_neg, Complex.neg_re,
      Complex.mul_I_re, neg_neg]
    exact im_points η y

/-- The coefficients of a window on the region. -/
def coeff (j : Tag) (y : ↥T) : ℝ := j.2.2 / j.2.1.card * if y.val ∈ j.2.1 then 1 else 0

theorem coeff_sum {j : Tag} (hj : j.2.1 ⊆ T) (X : Site → ℝ) :
    (∑ y : ↥T, coeff j y * X y.val) = j.2.2 / j.2.1.card * ∑ x ∈ j.2.1, X x := by
  simp only [coeff, mul_assoc, ← mul_sum]
  rw [sum_coe_sort T fun x => (if x ∈ j.2.1 then (1 : ℝ) else 0) * X x]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, inter_eq_right.mpr hj]

theorem abs_coeff (j : Tag) (y : ↥T) : |coeff j y| = coeff (j.1, j.2.1, |j.2.2|) y := by
  rw [coeff, coeff, abs_mul, abs_div, Nat.abs_cast]
  refine congrArg (fun r : ℝ => |j.2.2| / (j.2.1.card : ℝ) * r) ?_
  split <;> simp

theorem leg_ray {j : Tag} (hj : j.2.1 ⊆ T) (i : Fin 2) (τ : SpinConfiguration 2)
    (η : ↥T → Spin 2) : leg j i (fillRegion T τ η) =
      ray evaluation (coeff j) (fun _ => turn i) (points ↥T η) := by
  rw [leg, Relay.reading_apply, ← coeff_sum hj fun x => (fillRegion T τ η x).val i]
  refine sum_congr rfl fun y _ => congrArg (coeff j y * ·) ?_
  change (fillRegion T τ η y.val).val i = re (points ↥T η y * turn i)
  rw [re_turn, fillRegion, dite_eq_left y.property]

/-- The aligned moment of the windows with absolute amplitudes. -/
def crest (β : ℝ) (o : ↥T) (t : ι → Tag) (S : Finset ι) : ℝ :=
  state (first o) (last o) (freeCoupling β T T) (fun k : ↥T => push β T k.val)
    (fun x y => |coeff (t x) y|) S

theorem wall_le (hβ : 0 ≤ β) (o : ↥T) (τ : SpinConfiguration 2) (S : Finset ι) (t : ι → Tag)
    (k : ι → Fin 2) (ht : ∀ x ∈ S, (t x).2.1 ⊆ T) :
    |∫ σ, ∏ x ∈ S, leg (t x) (k x) σ ∂(updateLaw β T τ).toMeasure| ≤ crest β o t S := by
  let F : C(SpinConfiguration 2, ℝ) := ⟨fun σ => ∏ x ∈ S, leg (t x) (k x) σ,
    continuous_finsetProd _ fun x _ => Magnetic.Signs.continuous_leg _ _⟩
  have h := integral_wall β τ F (G := fun z => ∏ x ∈ S, ray evaluation (coeff (t x))
    (fun _ => turn (k x)) z) fun η => prod_congr rfl fun x hx => leg_ray (ht x hx) (k x) τ η
  change |∫ σ, F σ ∂_| ≤ _
  rw [h, crest, state, cosine_average, ← wall_average β o]
  exact product_le (bondCharge T) (fun _ => hβ) (fun _ => le_rfl) _ evaluation
    (fun x y => le_rfl) (fun x _ => turn (k x)) S

omit [DecidableEq ι] in
theorem crest_single (o : ↥T) (t : ι → Tag) {i : ι} (hj : (t i).2.1 ⊆ T) :
    crest β o t {i} = |(t i).2.2| / (t i).2.1.card *
      ∑ x ∈ (t i).2.1, ∫ σ, (σ x).val 0 ∂(updateLaw β T aligned).toMeasure := by
  let j : Tag := ((t i).1, (t i).2.1, |(t i).2.2|)
  let F : C(SpinConfiguration 2, ℝ) := ⟨leg j 0, Magnetic.Signs.continuous_leg _ _⟩
  have h := integral_wall β aligned F (G := fun z => ∏ x ∈ ({i} : Finset ι),
    ray evaluation (fun y => |coeff (t x) y|) 1 z) fun η => by
      rw [prod_singleton]
      refine (leg_ray (j := j) hj 0 aligned η).trans ?_
      exact congrArg₂ (fun c w => ray evaluation c w (points ↥T η))
        (funext fun y => (abs_coeff (t i) y).symm) (funext fun _ => ite_eq_left rfl)
  rw [aligned_bondPhase, wall_average β o, ← cosine_average] at h
  rw [crest, state, ← h]
  have hc (x : Site) : Continuous fun σ : SpinConfiguration 2 => (σ x).val 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_apply x).subtypeVal
  change (∫ σ, leg j 0 σ ∂_) = _
  simp only [leg, Relay.reading_apply]
  refine (integral_const_mul _ _).trans ?_
  exact congrArg (fun r : ℝ => |(t i).2.2| / ((t i).2.1.card : ℝ) * r)
    (integral_finsetSum _ fun x _ =>
      (hc x).integrable_of_hasCompactSupport (.of_compactSpace _))

theorem inner_translate {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (x y : Site) :
    (∫ σ, ⟪(σ x).val, (σ y).val⟫_ℝ ∂ν.toMeasure) = twoPoint ν (y - x) := by
  have h := (NonGaussian.Threshold.state_of_free hν).stationary x
  have hc : Continuous fun σ : SpinConfiguration 2 => ⟪(σ 0).val, (σ (y - x)).val⟫_ℝ :=
    (continuous_apply 0).subtypeVal.inner (continuous_apply (y - x)).subtypeVal
  rw [twoPoint]
  conv_rhs => rw [← h.map_eq, integral_map h.measurable.aemeasurable hc.aestronglyMeasurable]
  simp only [add_zero, add_sub_cancel]

theorem crest_pair {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (o : ↥T) {j l : Tag} (hj : j.2.1 ⊆ T) (hl : l.2.1 ⊆ T) :
    (∑ i : ↥T, |coeff j i| * ∑ k : ↥T, |coeff l k| * kernel (N := 2) 0 1 (first o) (last o)
        (freeCoupling betaChi T T) (fun k : ↥T => push betaChi T k.val) i k) ≤
      |j.2.2| / j.2.1.card * (|l.2.2| / l.2.1.card) *
        ∑ x ∈ j.2.1, ∑ y ∈ l.2.1, ∫ σ, ⟪(σ x).val, (σ y).val⟫_ℝ ∂ν.toMeasure := by
  have hk (i k : ↥T) : kernel (N := 2) 0 1 (first o) (last o) (freeCoupling betaChi T T)
      (fun k : ↥T => push betaChi T k.val) i k ≤ twoPoint ν (k.val - i.val) := by
    rw [← K_eq (first o) (last o) (freeCoupling betaChi T T) (push betaChi T)]
    exact K_le_free hν o (freeCoupling_nonneg betaChi_pos.le T T) (fun _ => le_rfl)
      (push_nonneg betaChi_pos.le T) i k
  have hs (i : ↥T) : (∑ k : ↥T, |coeff l k| * twoPoint ν (k.val - i.val)) =
      |l.2.2| / l.2.1.card * ∑ y ∈ l.2.1, twoPoint ν (y - i.val) := by
    simp only [abs_coeff]
    exact coeff_sum (j := (l.1, l.2.1, |l.2.2|)) hl fun y => twoPoint ν (y - i.val)
  have ho : (∑ i : ↥T, |coeff j i| * ∑ k : ↥T, |coeff l k| * twoPoint ν (k.val - i.val)) =
      |j.2.2| / j.2.1.card * (|l.2.2| / l.2.1.card) *
        ∑ x ∈ j.2.1, ∑ y ∈ l.2.1, twoPoint ν (y - x) := by
    simp only [hs, abs_coeff j]
    rw [coeff_sum (j := (j.1, j.2.1, |j.2.2|)) hj fun x =>
      |l.2.2| / l.2.1.card * ∑ y ∈ l.2.1, twoPoint ν (y - x), ← mul_sum, mul_assoc]
  simp only [inner_translate hν]
  rw [← ho]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (hk i k) (abs_nonneg _)) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wick
end
