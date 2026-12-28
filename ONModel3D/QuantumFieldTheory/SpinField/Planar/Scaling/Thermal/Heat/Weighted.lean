module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Base

/-! Uniform control of a weighted point word by the costs of its
individual pairs. The estimate is in the realized heated kernel. The
weights may depend on the normalized positions and may be very small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Component

open Critical Collision Filter MeasureTheory NonGaussian Pairing
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress (position)
open Reheat (kernel profile)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
  {β : ℕ → ℝ} {P : FieldLaw 2} {n : ℕ} {x : ℕ → Fin n → Site} {y : Config 2 n}
  {C : ℝ}

theorem weighted_row {b : ℝ} (hb : b ∈ Set.Ioc 0 betaChi) {z : ℝ} (hz : 0 ≤ z)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hC : 0 ≤ C)
    (l : Fin n → Fin 2) (v : Fin n → Site)
    (h : ∀ i j, i ≠ j → w i * w j * (z^2 * spinTwoPoint (XY.freeState b) (v j - v i)) ≤ C) :
    |(∏ i, w i) * (z^n * spinMoment (XY.freeState b) l v)| ≤
      pairSum (fun _ _ : Fin n => C) Finset.univ := by
  have hi := Mesh.planar_input hb.1 (hb.2.trans NonGaussian.Threshold.betaChi_le_critical)
  rw [abs_of_nonneg (mul_nonneg (Finset.prod_nonneg (fun i _ => hw i))
    (mul_nonneg (pow_nonneg hz _) (hi.positive n l v)))]
  have ht := weighted_le hb (fun i => w i * z) (fun i => mul_nonneg (hw i) hz) hC l v
    (fun i j hij => (le_of_eq (by ring)).trans (h i j hij))
  simpa only [spinMoment, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, integral_const_mul, mul_assoc] using ht

/-- Distinct limiting locations need no uniform positive separation
as this result is applied to a sequence of different configurations.
The mesh limit is taken first, at fixed locations. -/
theorem weighted_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) (hb : ∀ᶠ i in atTop, β i ∈ Set.Ioc 0 betaChi)
    (h : HasFieldLimit atTop (fun i => law (XY.freeState (β i)) S (probeUnit ν S p) (a i)) P)
    (hi : Function.Injective y) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hC : 0 ≤ C) (l : Fin n → Fin 2)
    (hc : ∀ i j, i ≠ j → w i * w j * kernel P (y j - y i) ≤ C) :
    |(∏ i, w i) * limit P l y| ≤ pairSum (fun _ _ : Fin n => C+1) Finset.univ := by
  let x (k : ℕ) (i : Fin n) := Collision.cell (a k) (y i)
  let z (k : ℕ) := (probeUnit ν S p (a k)).val
  have hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y) :=
    tendsto_pi_nhds.mpr fun i =>
      (tendsto_rounded (y i)).comp (Ratio.tendsto_atBot_of_vanishing ha)
  have ht : ∀ᶠ k in atTop, ∀ i j, i ≠ j → w i * w j *
      (z k ^ 2 * spinTwoPoint (XY.freeState (β k)) (x k j - x k i)) ≤ C+1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hn => (hn hij).elim
    have hd : Tendsto (fun k => position (a k) (x k j - x k i)) atTop (𝓝 (y j - y i)) := by
      refine ((tendsto_pi_nhds.mp hx j).sub (tendsto_pi_nhds.mp hx i)).congr fun k => ?_
      funext u
      simp only [position, Function.comp_apply, Pi.sub_apply, Int.cast_sub, mul_sub]
    have hm := Reheat.tendsto_kernel hν hS hp ha hb h (sub_ne_zero.mpr (hi.ne (Ne.symm hij))) hd
    exact ((hm.const_mul (w i * w j)).eventually_le_const
      ((hc i j hij).trans_lt (lt_add_one _))).mono fun _ h' _ => h'
  refine le_of_tendsto (((moving hν hS hp hb ha h l hi hx).const_mul _).abs) ?_
  filter_upwards [hb,ht] with k hk hh
  exact weighted_row hk (probeUnit ν S p (a k)).property.le w hw (by positivity) l (x k) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Component
