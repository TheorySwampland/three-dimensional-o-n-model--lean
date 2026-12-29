module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Cut.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Riemann.Window
import NonzeroQFT.RegularityOrder
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-! Removing configurations with nearly coincident times leaves a
compact part of each magnetic word whose reflected image is positive. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Infrared.Moving (sample word)
open Stress.Multiple.Expansion.Window (Block)
open Integral (leg leg_le tensor tensor_measurable)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_distinctAxisProjections)
open scoped Topology

private def separated (n m : ℕ) : Set (Config 2 n) :=
  ⋂ p : {p : Fin n × Fin n // p.1 ≠ p.2},
    {x | 1 / ((m : ℝ) + 1) ≤ |x p.val.1 0 - x p.val.2 0|}

private theorem separated_closed (n m : ℕ) : IsClosed (separated n m) := by
  apply isClosed_iInter
  intro p
  apply isClosed_le continuous_const
  have hcoord (j : Fin n) : Continuous (fun x : Config 2 n => x j 0) :=
    (continuous_apply (0 : Fin 3)).comp (continuous_apply j)
  exact ((hcoord p.val.1).sub (hcoord p.val.2)).abs

private theorem separated_ae (n : ℕ) :
    ∀ᵐ x : Config 2 n ∂volume, ∀ᶠ m in atTop, x ∈ separated n m := by
  filter_upwards [ae_distinctAxisProjections n] with x hx
  have h : ∀ᶠ m : ℕ in atTop, ∀ p : {p : Fin n × Fin n // p.1 ≠ p.2},
      1 / ((m : ℝ) + 1) ≤ |x p.val.1 0 - x p.val.2 0| :=
    eventually_all.mpr fun p => tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const
      (abs_pos.mpr (sub_ne_zero.mpr (fun he => p.property (hx 0 he))))
  exact h.mono fun m hm => by
    unfold separated
    exact Set.mem_iInter.mpr fun p => hm p

private theorem tensor_zero_outside {a : Spacing} (ha : a.val ≤ 1) (A : Block)
    (hA : ∀ j y, y ∈ tsupport ⇑(A.f j) → ‖y‖ < 16) (σ : SpinConfiguration 2)
    {x : Config 2 A.n} (hx : x ∉ Metric.closedBall 0 17) :
    tensor a A.l A.f σ x = 0 := by
  by_contra hn
  apply hx
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
  intro j
  have hj : A.f j (Collision.rounded a (x j)) ≠ 0 := fun hz =>
    hn (Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [leg,hz,zero_mul]))
  have hy := hA j _ (subset_tsupport _ hj)
  have hd : ‖x j - Collision.rounded a (x j)‖ ≤ a.val := by
    rw [← dist_eq_norm,dist_comm]
    exact Collision.rounded_dist a (x j)
  exact (norm_le_norm_sub_add _ _).trans (by linarith)

private theorem part_inter_ball {a : Spacing} (ha : a.val ≤ 1) (z : Spacing) (A : Block)
    (hA : ∀ j y, y ∈ tsupport ⇑(A.f j) → ‖y‖ < 16)
    {E : Set (Config 2 A.n)} (hE : MeasurableSet E) (σ : SpinConfiguration 2) :
    part a z A (E ∩ Metric.closedBall 0 17) σ = part a z A E σ := by
  unfold part
  apply congrArg ((Real.sqrt 2 * z.val)^A.n * ·)
  rw [← integral_indicator (hE.inter Metric.isClosed_closedBall.measurableSet),← integral_indicator hE]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ E
  · by_cases hb : x ∈ Metric.closedBall 0 17
    · have hx' : x ∈ E ∩ Metric.closedBall 0 17 := ⟨hx,hb⟩
      rw [Set.indicator_of_mem hx',Set.indicator_of_mem hx]
    · have hx' : x ∉ E ∩ Metric.closedBall 0 17 := fun he => hb he.2
      rw [Set.indicator_of_notMem hx',Set.indicator_of_mem hx,tensor_zero_outside ha A hA σ hb]
  · exact (Set.indicator_of_notMem (show x ∉ E ∩ Metric.closedBall 0 17 from
      fun he => hx he.1) _).trans (Set.indicator_of_notMem hx _).symm

theorem good_cut {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ}
    {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    (h : Realization S b a z Q) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) (A : Block) (hAc : A.compact)
    (hA : ∀ j y, y ∈ tsupport ⇑(A.f j) → ‖y‖ < 16) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (Config 2 A.n), IsCompact K ∧ (∀ x ∈ K, Rotation.Positive 0 (image x)) ∧
      ∀ᶠ k in atTop, (∫ σ, (sample hS (a k) (z k) (word A) σ -
        part (a k) (z k) A K σ)^2 ∂(XY.freeState (b k)).toMeasure) ≤ ε := by
  let D (m : ℕ) := (separated A.n m)ᶜ
  have hD (m) : MeasurableSet (D m) := (separated_closed A.n m).measurableSet.compl
  have hGone : ∀ᵐ x ∂volume, ∀ᶠ m in atTop, x ∉ D m :=
    (separated_ae A.n).mono fun x hx => hx.mono fun _ hm hm' => hm' hm
  obtain ⟨m,hm⟩ := part_vanish h hS hg hη hc hC A hAc D hD hGone hε
  let E := separated A.n m
  let K := E ∩ Metric.closedBall 0 17
  have hcl : IsClosed E := separated_closed A.n m
  refine ⟨K,(isCompact_closedBall _ _).inter_left hcl,?_,?_⟩
  · intro x hx
    have hnorm : ‖x‖ ≤ 17 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx.2
    refine image_positive hnorm fun i j he => by_contra fun hij => ?_
    have hb := Set.mem_iInter.mp hx.1 ⟨(i,j),hij⟩
    change 1 / ((m : ℝ) + 1) ≤ |x i 0 - x j 0| at hb
    change x i 0 = x j 0 at he
    rw [he,sub_self,abs_zero] at hb
    exact (not_le_of_gt (by positivity : 0 < 1 / ((m : ℝ) + 1))) hb
  filter_upwards [hm,Tendsto.eventually_le_const zero_lt_one h.fine] with k hk ha
  refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun σ => ?_))) hk
  have hi : Integrable (tensor (a k) A.l A.f σ) := by
    apply Integrable.fintype_prod (μ := fun _ => volume)
    intro j
    exact (Collision.integrable_rounded (A.f j) ha).abs.mono'
      (((Integral.measurable_leg (a k) (A.l j) (A.f j)).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall (leg_le (a k) (A.l j) (A.f j) σ))
  have hsplit := setIntegral_compl hcl.measurableSet hi
  change (sample hS (a k) (z k) (word A) σ -
    part (a k) (z k) A (E ∩ Metric.closedBall 0 17) σ)^2 = part (a k) (z k) A (D m) σ ^ 2
  rw [← part_univ hS ha,part_inter_ball ha (z k) A hA hcl.measurableSet]
  congr 1
  rw [part,part,part,Measure.restrict_univ,← mul_sub]
  exact congrArg _ hsplit.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible
end
