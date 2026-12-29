module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Limit.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Magnetic

/-! A finite record with compact magnetic windows pays at most the open shell projection norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar

open Critical Critical.Interaction Filter MeasureTheory
open Stress.Fixed
open Planar.Recovery.Cell (Row)
open QFTInfra.Foundation (Point)
open scoped InnerProductSpace Topology BoundedContinuousFunction
open Planar.Recovery.Prediction (row measurable_row)
open Planar.Recovery.Strong.Magnetic (info)
open Barrier.Limit (score_test score_eq test row_test sample_test response_test perturb)

variable {Q : FieldLaw 2} {F : Bond.Test} {r B : ℝ} {b : ℕ → Recovery.Cut} {j : ℕ}
variable {ν : State} {S : LatticeFamily} {f : RealTest} {a : ℕ → Spacing} {d : ℝ}

theorem record_bound (hb : Recovery.Block.Generates (shell r) Q b)
    (F : Bond.Test) (u : Row j → ℝ) (hu : ∀ x, |u x| ≤ 1) :
    (∫ ω, Barrier.Limit.score F (fun η => u (Recovery.Cell.read b j η)) ω ∂Q.toMeasure) ≤
      ‖project r (probe Q F)‖^2 := by
  let Y := fun ω => u (Recovery.Cell.read b j ω)
  have hm : Measurable[info (shell r)] (Recovery.Cell.read b j) := by
    let _ : MeasurableSpace (Field 2) := info (shell r)
    exact Measurable.of_eval fun k => (measurable_pi_apply k.val).comp
      (Recovery.Block.Magnetic.measurable_bits hb)
  have hy : MemLp Y 2 Q.toMeasure := MemLp.of_bound (row_test b u hu).1.aestronglyMeasurable
    1 (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hu _))
  have hg : Germ r (hy.toLp Y) := ⟨Y,(measurable_of_finite u).comp hm,hy,rfl⟩
  rw [score_eq _ (test F) (row_test b u hu)]
  refine le_of_eq_of_le ?_ (score (v := probe Q F) hg)
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
  refine congrArg₂ (· - ·) (congrArg (2 * ·) (integral_congr_ae ?_)) (integral_congr_ae ?_)
  · filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 Q.toMeasure ℝ F,
      hy.coeFn_toLp] with ω hF hY
    rw [probe,hF,hY,RCLike.inner_apply,starRingEnd_apply,star_trivial,mul_comm]
  · filter_upwards [hy.coeFn_toLp] with ω hY
    rw [hY,RCLike.inner_apply,starRingEnd_apply,star_trivial]

theorem fixed (hS : IsRawField S)
    (h : Tendsto (fun i => law ν S (probeUnit ν S f) (a i)) atTop (𝓝 Q))
    (hb : Recovery.Block.Generates (shell r) Q b) (F : Bond.Test)
    (u : Row j → ℝ) (hu : ∀ x, |u x| ≤ 1) (hd : 0 < d) :
    ∀ᶠ i in atTop, (∫ σ, Barrier.Limit.score (sample ν hS f (a i) F)
      (u ∘ row b j S (probeUnit ν S f) (a i)) σ ∂ν.toMeasure) ≤
      ‖project r (probe Q F)‖^2 + d := by
  have ht := score_test (test F) (row_test b u hu)
  have hh := Recovery.Block.Limit.lattice_integral hS h hb (j := j) ht.1
    (fun _ hw => by
      have ha := ((Recovery.Limit.locally_constant hw).fun_comp u).continuousAt
      exact (continuousAt_const.mul (F.continuous.continuousAt.mul ha)).sub (ha.mul ha))
    (by positivity : 0 ≤ 2 * ‖F‖ + 1) (fun ω => (Real.norm_eq_abs _).trans_le (ht.2 ω))
  exact (hh.eventually_lt_const ((record_bound hb F u hu).trans_lt
    (lt_add_of_pos_right _ hd))).mono fun _ hi => hi.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar
end
