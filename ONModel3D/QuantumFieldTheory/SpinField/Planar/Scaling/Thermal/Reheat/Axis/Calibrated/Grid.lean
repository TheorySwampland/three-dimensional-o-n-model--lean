module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Quadrature
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Integral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Integral.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Riemann.Window
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The thermal point limit represents the covariance for general
Schwartz tests, including overlaps and noncompact windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Collision (rounded rounded_le powerKernel ae_ne)
open Length.Return (Active)
open FirstZero.Ball (RealWord)
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C Δ : ℝ}

private theorem row_pair (hS : IsRawField S) (β : Length.Band) (a z : Spacing)
    (ha : a.val ≤ 1) (f g : RealTest) :
    Collision.pair (law (XY.freeState β) S (fun _ => z) a) f g =
      ∫ u : Point 2 × Point 2, Collision.grid (XY.freeState β) (fun _ => z) a u.1 u.2 *
        f (rounded a u.1) * g (rounded a u.2) := by
  let F := fun u : Point 2 × Point 2 =>
    Collision.grid (XY.freeState β) (fun _ => z) a u.1 u.2 * f (rounded a u.1) * g (rounded a u.2)
  have hw : Collision.pair (law (XY.freeState β) S (fun _ => z) a) f g =
      2 * RealWord (law (XY.freeState β) S (fun _ => z) a) ![0,0] ![f,g] := by
    simp only [Collision.pair, windowPair, RealWord, mixedMoment, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  have ht : (∫ u : Config 2 2, F (u 0,u 1)) = ∫ u, F u :=
    (volume_preserving_finTwoArrow (Point 2)).integral_comp' F
  rw [hw]
  change _ = ∫ u, F u
  rw [(Integral.row hS β ha z ![0,0] ![f,g]).2, ← integral_const_mul, ← ht]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have hb := Length.input β
  have hs := (Active.band β).twoPoint_neg (Collision.cell a (u 1) - Collision.cell a (u 0))
  simp only [neg_sub, Threshold.twoPoint_eq] at hs
  simp only [F, Integral.sample, Integral.tests, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, spinMoment, Function.comp_apply, Collision.grid, Threshold.twoPoint_eq]
  erw [hb.symmetric.coordinate_pair hb.reflected.stationary 0
    (Collision.cell a (u 0)) (Collision.cell a (u 1)), hs]
  norm_num only [show ((2:ℕ+):ℝ) = 2 by norm_num]
  ring

private theorem power_measurable :
    AEStronglyMeasurable (fun u : Point 2 × Point 2 => powerKernel Δ u.1 u.2) volume := by
  exact ((Collision.radius_continuous.measurable.comp (measurable_fst.sub measurable_snd)).pow_const
    (-2*Δ)).aestronglyMeasurable

theorem represents_power (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) (hQ : Q ∈ family S)
    (hp : ∀ r > (0:ℝ), profile Q r = r ^ (-2*Δ)) :
    FirstZero.Heat.Represents Q (powerKernel Δ) := by
  obtain ⟨b,a,z,h⟩ := hQ
  intro f g
  let F := fun u : Point 2 × Point 2 => powerKernel Δ u.1 u.2 * f u.1 * g u.2
  let R := fun i (u : Point 2 × Point 2) =>
    Collision.grid (XY.freeState (b i)) (fun _ => z i) (a i) u.1 u.2 *
      f (rounded (a i) u.1) * g (rounded (a i) u.2)
  obtain ⟨A,hA,hgrid⟩ := Integral.grid h hS hg hη hc hC
  let D := fun u : Point 2 × Point 2 =>
    A * ((1 + ‖u.1-u.2‖ ^ (-(2:ℝ))) * gridBound f u.1 * gridBound g u.2)
  have hD : Integrable D :=
    (Collision.integrable_envelope (p := 2) (by norm_num) (by norm_num) f g).const_mul A
  have ha := h.fine.eventually_le_const zero_lt_one
  have hd : ∀ᶠ i in atTop, ∀ u : Point 2 × Point 2, u.1 ≠ u.2 → ‖R i u‖ ≤ D u := by
    filter_upwards [hgrid, ha] with i hi hi' u hu
    have hx := hi u.2 u.1 hu.symm
    rw [Integral.edge, norm_sub_rev u.2 u.1] at hx
    have hpos : 0 ≤ Collision.grid (XY.freeState (b i)) (fun _ => z i) (a i) u.1 u.2 :=
      mul_nonneg (sq_nonneg _) ((Active.band (b i)).twoPoint_nonneg _)
    simp only [R, D, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos, ← mul_assoc]
    have hf := rounded_le f hi' u.1
    have hg' := rounded_le g hi' u.2
    exact mul_le_mul (mul_le_mul hx hf (abs_nonneg _) (hpos.trans hx)) hg'
      (abs_nonneg _) (mul_nonneg (hpos.trans hx) ((abs_nonneg _).trans hf))
  have ht (u : Point 2 × Point 2) (hu : u.1 ≠ u.2) :
      Tendsto (fun i => R i u) atTop (𝓝 (F u)) := by
    have he := Kelvin.pair_limit h hS hu
    rw [Kelvin.pair_eq hS ⟨b,a,z,h⟩ hu, hp _ (Collision.radius_pos (sub_ne_zero.mpr hu))] at he
    have hp' : Tendsto (fun i => Collision.grid (XY.freeState (b i)) (fun _ => z i) (a i) u.1 u.2)
        atTop (𝓝 (powerKernel Δ u.1 u.2)) := by
      refine he.congr fun i => ?_
      rw [Reconstruction.latticePair, Collision.grid, ← Threshold.twoPoint_eq,
        ← neg_sub (Collision.cell (a i) u.2) (Collision.cell (a i) u.1),
        (Active.band (b i)).twoPoint_neg]
    have hs := NonGaussian.Ratio.tendsto_atBot_of_vanishing h.fine
    exact (hp'.mul (f.continuous.continuousAt.tendsto.comp
      ((Collision.tendsto_rounded u.1).comp hs))).mul
        (g.continuous.continuousAt.tendsto.comp ((Collision.tendsto_rounded u.2).comp hs))
  have hm : ∀ᶠ i in atTop, AEStronglyMeasurable (R i) volume :=
    ha.mono fun i hi => (Collision.integrable_pair_grid _ _ f g (a i) hi).aestronglyMeasurable
  have hF : AEStronglyMeasurable F volume := (power_measurable.mul
    (f.continuous.measurable.comp measurable_fst).aestronglyMeasurable).mul
      (g.continuous.measurable.comp measurable_snd).aestronglyMeasurable
  refine ⟨hD.mono' hF ?_,?_⟩
  · filter_upwards [ae_ne] with u hu
    exact le_of_tendsto (ht u hu).norm (hd.mono fun _ hi => hi u hu)
  exact tendsto_nhds_unique_of_eventuallyEq (FirstZero.Heat.tendsto_pair h.field f g)
    (tendsto_integral_filter_of_dominated_convergence D hm
      (hd.mono fun _ hi => ae_ne.mono hi) hD (ae_ne.mono ht))
    (ha.mono fun i hi => row_pair hS (b i) (a i) (z i) hi f g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
