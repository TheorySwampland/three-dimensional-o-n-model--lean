module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Free
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Exposure.Four
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Passage
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A finite free graph carries the three near marks and the far
occupation. Pass its numerator to the infinite free state at the same
temperature, before taking any limit in the two radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Filter MeasureTheory NonGaussian Bridge Bridge.Sector Bridge.Arm Bridge.Occupation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Collision.Fusion (Slope)
open Collision.Fusion.Estimate (ExposureAt ChargesAt H excess)
open scoped Topology

variable {β : ℝ} (hb : 0 ≤ β) {Λ S Y : Finset Site} {r l : ℕ} {L : ℝ}
local notation "G" => freeGraph hb Λ
local notation "ν" => freeState β

theorem free_charge (p : XY.Charge ↥Λ) :
    XY.fourier (G).charge (G).coupling p ≤ Dipole.corr ν (relabel Subtype.val p) := by
  have h := readings_le_free_cluster hb le_rfl (Finset.Subset.refl Λ)
    eventually_subset_box (freeState_cluster β) p 1
  rw [readings_charge_one, readings_charge_one, ← freeGraph_fourier hb, ← readCharge_moment] at h
  exact h

namespace Visit
open Collision.Fusion.Estimate.Exposure (fourth balanced)
theorem four_at (ρ : Slope) (a b d : ↥Λ)
    (hL : 0 ≤ L) (hc : ChargesAt ρ ν d.val a.val b.val S r L)
    (hc' : ChargesAt ρ ν d.val b.val a.val S r L) (hl : 1 ≤ l) (hr : l ≤ r)
    (t : Fin 3 → ↥Λ) (ht : ∀ i, (t i).val ∈ S)
    (hd : Pairwise fun i j => (l : ℝ) ≤ dist (t i).val (t j).val) :
    (∫ s, time d s * ∏ i, time (t i) s ∂Occupation.law G a b) ≤
      L * ((l : ℝ)^(-ρ.val))^3 := by
  have hw (i) (hi : i ∈ List.ofFn (fun j => (t j).val)) : i ∈ S := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
    exact ht j
  have hp : (List.ofFn (fun j => (t j).val)).Pairwise fun y z => (l : ℝ) ≤ dist y z :=
    List.pairwise_ofFn.mpr fun _ _ hij => hd hij.ne
  suffices (∫ s, ((d :: List.ofFn t).map fun i => time i s).prod ∂Occupation.law G a b) ≤
      L * ((l : ℝ)^(-ρ.val))^3 by
    simpa only [List.map_cons, List.prod_cons, List.map_ofFn, List.prod_ofFn,
      Function.comp_apply] using this
  refine fourth G a b _ (by simp) (by positivity) fun X Y h hX hY => (free_charge hb _).trans ?_
  rw [map_mul, map_pow, map_div, relabel_labels, relabel_labels, map_div,
    relabel_evaluation, relabel_evaluation]
  have hv := h.map Subtype.val
  rw [List.map_cons, List.map_ofFn, List.map_append] at hv
  exact balanced hc hc' hl hr hw hp hv (by rwa [List.length_map]) (by rwa [List.length_map])

def tilted (a b d : ↥Λ) : Measure (History ↥Λ) :=
  (Occupation.law G a b).withDensity (fun s => ENNReal.ofReal (time d s))

instance finite_tilted (a b d : ↥Λ) : IsFiniteMeasure (tilted hb a b d) := by
  have hi : Integrable (time d) (Occupation.law G a b) := by
    refine (integrable_const (1 : ℝ)).mono' (time_measurable d).aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (time_bound d s).1]
    exact (time_bound d s).2
  exact isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral

theorem integral_tilted (a b d : ↥Λ) (f : History ↥Λ → ℝ) :
    (∫ s, f s ∂tilted hb a b d) = ∫ s, time d s * f s ∂Occupation.law G a b := by
  rw [tilted, integral_withDensity_eq_integral_toReal_smul
    (time_measurable d).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun s => by
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (time_bound d s).1])

theorem mass_le (a b d : ↥Λ) :
    (tilted hb a b d).real Set.univ ≤ H ν d.val a.val b.val := by
  have ht := integral_tilted hb a b d (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one, Occupation.first] at ht
  rw [ht]
  refine (half_le_self (pairResponse_nonneg G zero_le_one a b d)).trans ?_
  simp only [pairResponse_eq, Graph.weaken_one, Pi.one_apply, Real.sqrt_one, one_mul]
  rw [← Current.fourier_inv, inv_div]
  refine (free_charge hb _).trans_eq ?_
  rw [map_div, map_pow, map_mul, relabel_evaluation, relabel_evaluation, relabel_evaluation, sq]
  rfl

/-- The finite-volume subtraction uses the two actual endpoints. A
translation of a free finite box would change its boundary. -/
def finiteExcess (Λ : Finset Site) (x u v y : Site) : ℝ :=
  Dipole.mixed (freeLaw β Λ) x y v u / 4 -
    freeResponse hb Λ u v * (fourPoint (freeLaw β Λ) x x y y / 2)

theorem lower (a b d j : ↥Λ) :
    finiteExcess hb Λ d.val a.val b.val j.val ≤ ∫ s, time j s ∂tilted hb a b d := by
  rw [integral_tilted, finiteExcess, freeResponse, dite_eq_left ⟨a.property, b.property⟩]
  have h := Occupation.second G a b d j
  rw [residual_one, residual_one, Current.monomial_mul, Current.monomial_mul, charge_unit,
    charge_unit, charge_double, charge_double] at h
  have he : evaluation b * evaluation d ^ 2 / (evaluation a * evaluation j ^ 2) =
      evaluation d ^ 2 / evaluation j ^ 2 * (evaluation b / evaluation a) := by
    rw [div_mul_div_comm, mul_comm (evaluation d ^ 2), mul_comm (evaluation j ^ 2)]
  rw [he, freeGraph_fourier, ← readCharge_moment, map_mul, map_div, map_pow, map_pow,
    relabel_evaluation, relabel_evaluation, map_div, relabel_evaluation, relabel_evaluation,
    sq (evaluation d), sq (evaluation j), freeGraph_fourPoint] at h
  exact h

theorem tendsto_finiteExcess (x u v y : Site) :
    Tendsto (fun Λ => finiteExcess hb Λ x u v y) atTop (𝓝 (excess ν x u v y)) := by
  have hm := tendsto_readCharge hb
    (evaluation x ^ 2 / evaluation y ^ 2 * (evaluation v / evaluation u))
  have hΛ : ∀ U : Finset Site, ∀ᶠ V : Finset Site in atTop, U ⊆ id V :=
    fun U => eventually_ge_atTop U
  exact (hm.div_const 4).sub ((tendsto_freeResponse hb hΛ u v).mul
    ((tendsto_fourPoint hb hΛ x x y y).div_const 2))

private theorem marked {ρ : Slope} (a b d : ↥Λ)
    (j : Site → ↥Λ) (hj : ∀ y ∈ Y, (j y).val = y) (hL : 0 ≤ L)
    (hc : ChargesAt ρ ν d.val a.val b.val Y r L) (hc' : ChargesAt ρ ν d.val b.val a.val Y r L) :
    NearLeg.MarkedLaw (tilted hb a b d) (fun y => time (j y)) Y 3 r ρ.val
      (max L (H ν d.val a.val b.val)) := by
  refine ⟨fun _ _ => time_measurable _, fun _ _ => time_bound _, ?_, ?_⟩
  · intro y _
    refine le_trans (integral_mono_of_nonneg
      (Eventually.of_forall fun s => pow_nonneg (time_bound (j y) s).1 3)
      (integrable_const (1 : ℝ))
      (Eventually.of_forall fun s => pow_le_one₀ (time_bound (j y) s).1
        (time_bound (j y) s).2)) ?_
    rw [integral_const, smul_eq_mul, mul_one]
    exact (mass_le hb a b d).trans (le_max_right _ _)
  · intro l hl hr t ht hd
    have hm (i) : (j (t i)).val ∈ Y := by rw [hj _ (ht i)]; exact ht i
    have hs : Pairwise fun i k => (l : ℝ) ≤ dist (j (t i)).val (j (t k)).val := by
      intro i k hik
      rw [hj _ (ht i), hj _ (ht k)]
      exact hd hik
    rw [integral_tilted]
    exact (four_at hb ρ a b d hL hc hc' hl hr (j ∘ t) hm hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end Visit

open Visit

include hb in
/-- Choose one volume large enough for all the lower bounds on Y.
The mass and separated third moment already satisfy their final upper
bounds in every such volume. -/
theorem exposure_at (ρ : Slope) : ExposureAt ρ ν := by
  intro x u v Y r L hL hc hc' ε hε
  have he : ∀ᶠ Λ : Finset Site in atTop, ∀ y ∈ Y,
      excess ν x u v y ≤ finiteExcess hb Λ x u v y + ε := by
    refine (eventually_all_finset Y).mpr fun y _ => ?_
    filter_upwards [(tendsto_finiteExcess hb x u v y).eventually_const_lt
      (sub_lt_self _ hε)] with Λ h
    exact sub_le_iff_le_add.mp h.le
  obtain ⟨Λ, hΛ, hs, h⟩ := ((eventually_ge_atTop ({0,x,u,v} : Finset Site)).and
    ((eventually_ge_atTop Y).and he)).exists
  let a : ↥Λ := ⟨u, hΛ (by simp)⟩
  let b : ↥Λ := ⟨v, hΛ (by simp)⟩
  let d : ↥Λ := ⟨x, hΛ (by simp)⟩
  let j := retract (Λ := Λ) (show (0 : Site) ∈ Λ from hΛ (by simp))
  have hj (y : Site) (hy : y ∈ Y) : (j y).val = y := retract_val _ (hs hy)
  refine ⟨History ↥Λ, inferInstance, tilted hb a b d, inferInstance, fun y => time (j y),
    mass_le hb a b d, ?_, Visit.marked hb a b d j hj hL hc hc'⟩
  intro y hy
  have ht := Visit.lower hb a b d (j y)
  rw [hj y hy] at ht
  exact (h y hy).trans (add_le_add_left ht _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
