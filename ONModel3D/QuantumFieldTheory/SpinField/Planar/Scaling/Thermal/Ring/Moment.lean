module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection.Labels
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Ensemble
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Expand the two actual windows in positive and negative site labels.
Ginibre comparison is termwise even with different endpoint units.
On the diagonal the balanced chain estimate bounds the eighth moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Endpoint

open MeasureTheory StatisticalMechanics PhaseDiagram FixedCenter.Four Exclusion
open NonGaussian.Bridge.Sector NonGaussian.Bridge.Chain NonGaussian.Bridge.Prediction
open NonGaussian.Bridge.Chain.Projection (planar front back)
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (g : NonGaussian.Bridge.Graph I E)

omit [DecidableEq I] in
private theorem integral_term (p n : I → ℕ) :
    (∫ z, (Clone.term 1 p n z).re ∂Word.law g.charge g.coupling) = residual g 1 p n := by
  rw [residual_one, ← Word.integral_charge]
  simp [Clone.term, XY.Current.complexTest_apply, XY.re]

private theorem mixed (v w : I → ℝ) (k : ℕ) :
    (∫ z, (planar v 1 z ^ k * conj (planar w 1 z ^ k)).re ∂Word.law g.charge g.coupling) =
      labelSum v k (fun p => labelSum w k (residual g 1 p)) := by
  let μ := Word.law g.charge g.coupling
  have hi (p n : I → ℕ) : Integrable (fun z => (Clone.term 1 p n z).re) μ :=
    (Complex.continuous_re.comp (Clone.term 1 p n).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hw (p : I → ℕ) := labelSum_integral w k (μ := μ)
    (f := fun n z => (Clone.term 1 p n z).re) (hi p)
  have hv := labelSum_integral v k (μ := μ)
    (f := fun p z => labelSum w k fun n => (Clone.term 1 p n z).re) (fun p => (hw p).1)
  have he (p : I → ℕ) : labelSum w k (residual g 1 p) =
      ∫ z, labelSum w k (fun n => (Clone.term 1 p n z).re) ∂μ := by
    rw [← (hw p).2]
    exact congrArg (labelSum w k) (funext fun n => (integral_term g p n).symm)
  simp_rw [he]
  rw [hv.2]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hn (p : I → ℕ) : labelSum w k (fun n => (Clone.term 1 p n z).re) =
      (conj (planar w 1 z) ^ k * Clone.term 1 p 0 z).re := by
    simpa only [add_zero] using back 1 w z k p 0
  simp_rw [hn]
  simpa only [add_zero, Clone.term_zero, mul_one, map_pow] using
    (front 1 v z k 0 0 (conj (planar w 1 z) ^ k)).symm

variable {Λ : Finset Site} {n : ℕ} {t : ℝ}

/-- A nonnegative finite profile in the critical endpoint unit. -/
def profile (Λ : Finset Site) (t : ℝ) (n : ℕ) (x : ↥Λ) : ℝ :=
  if x.val ∈ sites t n then (unit t n)⁻¹ else 0

theorem profile_nonneg (Λ : Finset Site) (ht : 0 < t) (hn : 0 < n) :
    0 ≤ profile Λ t n :=
  fun _ => ite_nonneg (inv_nonneg.mpr (unit_pos ht hn).le) le_rfl

theorem magnetic_eq_planar (hΛ : sites t n ⊆ Λ) (z : ↥Λ → Circle) :
    magnetic t n (spin Λ z) = planar (profile Λ t n) 1 z := by
  let D := (sites t n).subtype (fun x => x ∈ Λ)
  rw [magnetic, ← Finset.sum_subtype_of_mem (fun x => phase (spin Λ z x))
    (fun _ hx => hΛ hx : ∀ x ∈ sites t n, x ∈ Λ), Finset.sum_div, planar,
    ← Finset.sum_subset (Finset.subset_univ D)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [phase_spin z i.property, profile, ite_eq_left (Finset.mem_subtype.mp hi)]
    simp [Clone.amplitude, div_eq_inv_mul]
  · intro i _ hi
    rw [profile, ite_eq_right (mt Finset.mem_subtype.mpr hi), Complex.ofReal_zero, zero_mul]

variable (G : NonGaussian.Bridge.Graph ↥Λ E)

/-- Positive expansion of the normalized fourth-power pairing. -/
theorem pairing_eq (hi : sites t n ⊆ Λ) (ho : sites 1 n ⊆ Λ) :
    pairing (spin Λ) (angles G) t n =
      labelSum (profile Λ t n) 4 (fun p => labelSum (profile Λ 1 n) 4 (residual G 1 p)) := by
  have hc : Continuous fun z => magnetic t n (spin Λ z) ^ 4 * conj (magnetic 1 n (spin Λ z) ^ 4) :=
    (((continuous_magnetic t n).comp (continuous_spin Λ)).pow 4).mul
      (Complex.continuous_conj.comp (((continuous_magnetic 1 n).comp (continuous_spin Λ)).pow 4))
  refine (integral_re (μ := (angles G).toMeasure)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).symm.trans ?_
  simp_rw [RCLike.re_to_complex, magnetic_eq_planar hi, magnetic_eq_planar ho]
  exact mixed G _ _ 4

theorem pairing_nonneg (hi : sites t n ⊆ Λ) (ho : sites 1 n ⊆ Λ) (ht : 0 < t) (hn : 0 < n) :
    0 ≤ pairing (spin Λ) (angles G) t n := by
  rw [pairing_eq G hi ho]
  exact labelSum_nonneg (profile_nonneg Λ ht hn) 4 fun _ =>
    labelSum_nonneg (profile_nonneg Λ zero_lt_one hn) 4 fun _ => residual_nonneg ..

/-- Increasing couplings on the same set of bonds increases the pairing. -/
theorem pairing_mono (H : NonGaussian.Bridge.Graph ↥Λ E)
    (he : G.charge = H.charge) (hJ : G.coupling ≤ H.coupling)
    (hi : sites t n ⊆ Λ) (ho : sites 1 n ⊆ Λ) (ht : 0 < t) (hn : 0 < n) :
    pairing (spin Λ) (angles G) t n ≤ pairing (spin Λ) (angles H) t n := by
  rw [pairing_eq G hi ho, pairing_eq H hi ho]
  refine labelSum_mono (profile_nonneg Λ ht hn) 4 fun p =>
    labelSum_mono (profile_nonneg Λ zero_lt_one hn) 4 fun r => ?_
  rw [residual_one, residual_one, he, XY.fourier_eq, XY.fourier_eq]
  exact XY.comparison _ G.nonneg hJ 1 _ 1

/-- The chain bound gives a factor of `4!` for the eighth moment of
one complex window, with the variance computed at the actual couplings. -/
theorem eighth_le (hi : sites t n ⊆ Λ) (ht : 0 < t) (hn : 0 < n) :
    eighth (spin Λ) (angles G) t n ≤ 24 * variance G (profile Λ t n) 1 ^ 4 := by
  let w := profile Λ t n
  have h : eighth (spin Λ) (angles G) t n = raw G w 4 1 := by
    rw [eighth_eq]
    refine Eq.trans ?_ (mixed G w w 4)
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [magnetic_eq_planar hi, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h, show raw G w 4 1 = 24 * family G w 4 1 by
    rw [family]; norm_num [Nat.factorial]; ring]
  exact mul_le_mul_of_nonneg_left
    (Marks.family_le G (profile_nonneg Λ ht hn) 4 zero_le_one le_rfl) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Endpoint
