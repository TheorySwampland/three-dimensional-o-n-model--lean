module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Definition

/-! The entrance mixture is a positive linear operation on the
remaining graph readings. Each squared radius inside the stopping
region retains its original value, including the entrance vertex. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage

open MeasureTheory NonGaussian Bridge
open scoped ENNReal Classical

variable {I E Ω : Type} [MeasurableSpace Ω] [Fintype I] [Fintype E] [DecidableEq I]
    {z : Stage I E Ω} {f g : z.Reading}

theorem mix_mono (hz : z.Valid)
    (h : ∀ x ∈ z.ends, ∀ e q, z.Fresh x q → f x e q ≤ g x e q) :
    z.mix f ≤ z.mix g := by
  refine Finset.sum_le_sum fun i _ => tsum_le_tsum fun e => ?_
  exact arrival_mono z.graph hz.nonnegative fun t ht ht' hu =>
    h _ (z.pick_mem i) e (t 0)
      ⟨ht,ht',fun j hj => hu j (fun hm => e.property.2.1 j hm hj)⟩

theorem mix_scale (hf : z.Known f) (r : ℝ≥0∞) :
    z.mix (fun x e q => r * f x e q) = r * z.mix f := by
  rw [mix,mix,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [atCell,atCell,← ENNReal.tsum_mul_left]
  exact tsum_congr fun e => arrival_const_mul z.graph _ _ _ _ r (hf _ e)

theorem mix_add (hf : z.Known f) (g : z.Reading) :
    z.mix (fun x e q => f x e q + g x e q) = z.mix f + z.mix g := by
  rw [mix,mix,mix,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [atCell,atCell,atCell,← tsum_add]
  refine tsum_congr fun e => ?_
  have hm : Measurable (fun t : Bridge.History I =>
      f (z.pick i) e (t 0) * ENNReal.ofReal (vacuum z.graph (t 0))) :=
    (hf _ e).mul (((continuous_vacuum z.graph).measurable.comp (measurable_pi_apply 0)).ennreal_ofReal)
  unfold arrival
  split
  · simp only [add_mul,run_add z.graph _ _ hm,ENNReal.div_eq_inv_mul,mul_add]
  · rw [zero_add]

theorem mix_fin {ι : Type} {F : ι → z.Reading}
    (hF : ∀ i, z.Known (F i)) (T : Finset ι) :
    z.mix (fun x e q => ∑ i ∈ T, F i x e q) = ∑ i ∈ T, z.mix (F i) := by
  simp only [mix,atCell]
  rw [Finset.sum_comm (s := T)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  exact tsum_congr fun e => arrival_sum z.graph T z.initial z.start e.val.2 e.val.1
    (F := fun k t => F k (z.pick i) e (t 0)) (fun k => hF k _ e)

theorem known_start (z : Stage I E Ω) : z.Known z.startRow :=
  fun x e => (row_measurable z.graph e.val.2 (z.targets x) 1).const_mul _

theorem known_pass (z : Stage I E Ω) : z.Known z.passRow :=
  fun x e => row_measurable z.graph e.val.2 (z.targets x) (z.pass x e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage
