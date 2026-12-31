module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Tilt.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Isotropy
import Mathlib.Tactic.Positivity

/-! Remove only the weights in a smaller prescribed chart.
The marginal of the spin is independent of the chart used for
the reading. Conditional on it the full fine word sums to one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical Scaling
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2
open Stress.Fixed (IsBoundedObservable)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine group)
open Angle (flat tilt)
open Real (exp)

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace X] {m R r L : ℕ} {v : Site} {e : Experiment (Word A m) X}

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
private theorem cost_tilt {W : Site → Word A m → ℝ}
    (hw : ∀ i ∈ box r, ∀ z, exp (W i z) ≤ 3/2) (x : Word (Word A m) r) :
    exp (tilt W r x) ≤ (3/2:ℝ)^(box r).card := by
  rw [tilt,Real.exp_sum]
  exact (prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun i hi => hw i hi _)).trans_eq
    (prod_const _)

theorem strip (g : Tilt.Field e v R R L) (b : Tilt.Field e v r r L)
    (hs : g.spin = b.spin) (hw : ∀ i ∈ box r, ∀ z, exp (b.W i z) ≤ 3/2)
    {F : Ω → ℝ} (hf : IsBoundedObservable F) :
    (∫ q, F q.2 ∂g.joint.toMeasure) ≤
      (3/2:ℝ)^(box r).card * ∫ σ, b.G σ*|F σ| ∂b.ν.toMeasure := by
  have he : (∫ q, F q.2 ∂g.joint.toMeasure) = ∫ x, F (b.spin x) ∂e.μ.toMeasure := by
    change (∫ q, F q.2 ∂e.μ.toMeasure.map (Tilt.jointRead e g.spin v R)) = _
    rw [integral_map (Tilt.joint_measurable e g.measurable v R).aemeasurable
      (show Measurable (fun q : Word A (combine R m) × Ω => F q.2) from hf.1.comp measurable_snd).aestronglyMeasurable,hs]
    rfl
  let a := Tilt.event (R := r) e v
  have ha : Pairwise (Function.onFun Disjoint a) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hx hy => h (Eq.trans (Eq.symm hx) hy)
  have hi : Integrable (fun x => F (b.spin x)) e.μ.toMeasure := by
    obtain ⟨B,hB⟩ := hf.2
    exact Integrable.of_bound (hf.1.comp b.measurable).aestronglyMeasurable B
      (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hB _))
  have ht := integral_iUnion_fintype (Tilt.event_known e v) ha (fun _ => hi.integrableOn)
  rw [show (⋃ x, a x) = Set.univ from Set.eq_univ_of_forall fun _ => Set.mem_iUnion.mpr ⟨_,rfl⟩,
    setIntegral_univ] at ht
  rw [he,ht]
  simp_rw [b.sample _ _ hf]
  have hu (x : Word (Word A m) r) : Integrable (fun σ =>
      b.G σ * exp (tilt b.W r x) * b.P.weight (flat x) σ * F σ) b.ν.toMeasure := by
    obtain ⟨hm,hb⟩ := b.P.weight_test (flat x)
    have hc : IsBoundedObservable (fun _ : Ω => exp (tilt b.W r x)) :=
      ⟨measurable_const,_,fun _ => le_rfl⟩
    exact (((b.bounded.mul hc).mul ⟨hm,1,hb⟩).mul hf).integrable _
  rw [← integral_finsetSum _ (fun x _ => hu x),← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun x _ => hu x)
    (((b.bounded.mul hf.abs).integrable _).const_mul _) fun σ => ?_
  have ht : (∑ x : Word (Word A m) r, b.P.weight (flat x) σ) = 1 :=
    ((group A r m).symm.sum_comp fun y => b.P.weight y σ).trans (b.P.array _ σ).total
  refine le_trans (sum_le_sum fun x _ => ?_) (show (∑ x : Word (Word A m) r,
    b.G σ * (3/2:ℝ)^(box r).card * b.P.weight (flat x) σ * |F σ|) ≤ _ by
      rw [← sum_mul,← mul_sum,ht,mul_one,mul_comm (b.G σ),mul_assoc])
  have hg := b.nonneg σ
  have hp := (b.P.weight_pos (flat x) σ).le
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cost_tilt hw x) hg) hp)
      (abs_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
