module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Infinite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Reweight.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Reweight.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Cover.Single

/-! The ordinary comparison tested on the inverse temperature change
bounds the cost of normalizing the cut relative to the critical vacuum.
The missing-sign comparison hence uses precisely the density already
appearing in the one-wall bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open XY.Current (internalBonds mem_internal)
open Thermal.Ring (inner radius)
open Thermal.Ring.Lattice (band coupling state)
open Wall (Geometry)

open Stress.Fixed.Construction.WallGate.Door (tilt mass mass_pos tilt_pos continuous_tilt)
open NonGaussian (betaChi)
open Current (standardCurvature)
open Ring.Lattice (shift continuous_shift)
open Wall (vacuum)
open scoped Topology

variable {B K n : ℕ} {p : Wall.Pair} {C b : ℝ} {F : SpinConfiguration 2 → ℝ}

theorem heated (K R : ℕ) (b : ℝ) (F : SpinConfiguration 2 → ℝ) :
    (∫ σ, F σ ∂(state K R b).toMeasure) =
      (∫ σ, F σ * Real.exp (shift K R b σ) ∂vacuum) / ∫ σ, Real.exp (shift K R b σ) ∂vacuum := by
  rw [state, ProbabilityMeasure.coe_mk, integral_tilted, ← integral_div]
  exact integral_congr_ae (.of_forall fun σ => by
    dsimp only
    rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm])

theorem partition_pos (K R : ℕ) (b : ℝ) :
    0 < ∫ σ, Real.exp (shift K R b σ) ∂vacuum :=
  integral_exp_pos ((continuous_shift K R b).rexp.integrable_of_hasCompactSupport
    (.of_compactSpace _))

private theorem inverse (K R : ℕ) (b : ℝ) (F : SpinConfiguration 2 → ℝ) :
    (∫ σ, Real.exp (-(shift K R b σ)) * F σ ∂(state K R b).toMeasure) =
      (∫ σ, F σ ∂vacuum) / ∫ σ, Real.exp (shift K R b σ) ∂vacuum := by
  rw [heated]
  exact congrArg (· / _) (integral_congr_ae (.of_forall fun σ => by
    dsimp only
    rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]))

theorem normalization (hg : Geometry p B K n) (hr : Ready B K n)
    (hc : ∀ r : ℕ, 1 ≤ r → standardCurvature r ≤ C)
    (hb : 0 ≤ b) (hb' : b ≤ betaChi) (e : Bool) :
    mass (state K (radius B K n) b) (bonds B K n e) ≤
      price C * mass (XY.freeState betaChi) (bonds B K n e) := by
  let R := radius B K n
  have hd := (shift_depends K R b).mono
    (show (band K R : Set Site) ⊆ annulus B K n from band_annulus hg)
  have hh := ordinary_limit hg hr hc hb hb' e (continuous_shift K R b).neg.rexp
    (fun _ => (Real.exp_pos _).le) (fun _ _ h => congrArg (fun x => Real.exp (-x)) (hd h))
  have hi := inverse K R b (fun _ => 1)
  simp only [mul_one, integral_const, probReal_univ, one_smul] at hi
  simp only [Pi.neg_apply] at hh
  rw [hi, inverse K R b, div_mul_eq_mul_div, one_mul, ← mul_div_assoc,
    div_le_div_iff_of_pos_right (partition_pos K R b)] at hh
  exact hh

theorem restored (hg : Geometry p B K n) (hr : Ready B K n)
    (hc : ∀ r : ℕ, 1 ≤ r → standardCurvature r ≤ C)
    (hb : 0 ≤ b) (hb' : b ≤ betaChi) (e : Bool)
    (hf : Continuous F) (hp : ∀ σ, 0 ≤ F σ)
    (hd : DependsOn F (remaining p e)) (j : Bool × Bool) :
    let P := state K (radius B K n) b
    let J := coupling K (radius B K n) b
    (∫ σ, prediction J B K n j σ * F σ * Cover.density (bonds B K n e) σ ∂P.toMeasure) ≤
      price C ^ 3 * ∫ σ, F σ ∂P.toMeasure := by
  intro P J
  let D := bonds B K n e
  let G (σ : SpinConfiguration 2) := prediction J B K n j σ * F σ
  have hg' : Continuous G := (continuous_prediction (coupling_nonneg _ _ hb) hg j).mul hf
  have hn : 0 ≤ ∫ σ, G σ ∂P.toMeasure :=
    integral_nonneg fun _ => mul_nonneg measureReal_nonneg (hp _)
  have hu : (∫ σ, G σ ∂P.toMeasure) ≤ ∫ σ, F σ ∂P.toMeasure := by
    refine integral_mono (hg'.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hf.integrable_of_hasCompactSupport (.of_compactSpace _)) fun σ => ?_
    exact mul_le_of_le_one_left (hp σ) (Bond.chance_le J (miss B K n j) σ)
  have ht := missing_limit hg hr hc hb hb' e hf hp hd j
  have hm := normalization hg hr hc hb hb' e
  change (∫ σ, G σ * (tilt D σ / mass (XY.freeState betaChi) D) ∂P.toMeasure) ≤ _
  simp only [← mul_div_assoc, integral_div]
  rw [div_le_iff₀ (mass_pos _ _)]
  refine ht.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) hm
    (mass_pos _ _).le (mul_nonneg (sq_nonneg _) (hn.trans hu))).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single
end
