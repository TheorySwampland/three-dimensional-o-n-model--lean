module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Expansion

/-! A single active cell carries the real perturbation of the word weight. The unmodified row is exactly the sum of the original word measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum

open Finset hiding expect
open MeasureTheory Reference
open Reflect.Readout (expect)
open Recovery.Letter (Word)
open Translation (Tilt Positive)
open scoped Classical

variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
    {m : ℕ} {V : Finset Site} {T : Tilt (Word A m)} {τ : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : Word A m → E) {δ K : ℝ}

def change (T : Tilt (Word A m)) (τ : ℝ) (i : Site) :=
  ∑ w, (T.u i w τ).re • q w

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem price (i : Site) :
    ∑ w, Precision.Chart.price T τ i w • q w = (∑ w, q w) + change q T τ i := by
  simp only [Precision.Chart.price,Complex.add_re,Complex.one_re,add_smul,one_smul,
    sum_add_distrib,change]

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem cost (hd : T.Disk δ K) (ht : |τ| < δ) (i : Site) :
    ‖change q T τ i‖ ≤ (K * |τ|) * ∑ w, ‖q w‖ := by
  have hm : (τ:ℂ) ∈ Metric.ball 0 δ := by
    simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using ht
  rw [change,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hc := (Complex.abs_re_le_norm (T.u i w τ)).trans (hd.bound i w _ hm)
  simpa only [Complex.norm_real,Real.norm_eq_abs] using hc

theorem expand (O : ContinuousMultilinearMap ℝ (fun _ : ↥V => E) ℝ)
    (hp : Positive T τ)
    (hq : ∀ x : ↥V → Word A m, O (fun i => q (x i)) = Precision.Chart.exposed T τ V x)
    {u : E} (hu : ∑ w, q w = u) :
    (∑ X ∈ V.powerset, O (fun i => if i.val ∈ X then change q T τ i.val else u)) =
      (T.partition τ).re := by
  have he := partition O (fun _ => q) hp hq
  simp only [price,hu] at he
  simpa only [one_smul,one_pow,one_mul,he] using
    (Translation.Reversal.Origin.expand O 1 (fun i => change q T τ i.val) (fun _ => u)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum
end
