module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Layer
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Spatial norms measured by the actual square-integrable
increments. Finite words determine the full dual and the same layers
pay for the correction of the moving law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Sample

open MeasureTheory Reference Filter Finset Clipping
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Tests A E} {q : Letters A} (Q : Sample B q) (L : Exhaustion)

def amount (w : ℕ → ℝ) (f : E) (n : ℕ) := w n * ‖Q.embed (Q.slice L n f)‖

/-- A fixed spatial norm on the test core. The space need not be
complete. The norm of each spatial block is computed under q. -/
structure LayerNorm (w : ℕ → ℝ) : Prop where
  weight : ∀ n, 1 ≤ w n
  sum : ∀ f, HasSum (Q.amount L w f) ‖f‖

theorem increment (p : Letters A) (f : E) (n : ℕ) :
    square ((Q.tower p L).law (n+1)) (fun x => (Q.tower p L).increment n x f) =
      ‖Q.embed (Q.slice L (n+1) f)‖ := by
  rw [slice,_root_.sub_apply,localize_apply,localize_apply,projection,projection,
    B.expand_refine (L.increase (Nat.le_succ n)),B.expand_sub]
  refine Eq.trans ?_ (Real.sqrt_sq (norm_nonneg _))
  rw [Q.norm_expand]
  rfl

variable {Q L} {w v : ℕ → ℝ}

namespace LayerNorm

variable (h : Q.LayerNorm L w)

include h

theorem nonneg (f : E) (n : ℕ) : 0 ≤ Q.amount L w f n :=
  mul_nonneg (zero_le_one.trans (h.weight n)) (norm_nonneg _)

theorem finite (f : E) (N : ℕ) : ∑ n ∈ range N, Q.amount L w f n ≤ ‖f‖ :=
  ((h.sum f).summable.sum_le_tsum _ (fun n _ => h.nonneg f n)).trans_eq (h.sum f).tsum_eq

theorem residual (f : E) (n : ℕ) :
    ‖f - Q.localize (L.box n) f‖ = ‖f‖ - ∑ j ∈ range (n+1), Q.amount L w f j := by
  let g := f - Q.localize (L.box n) f
  have he : HasSum (fun j => Q.amount L w f j - Q.amount L w g j) (‖f‖ - ‖g‖) :=
    (h.sum f).sub (h.sum g)
  have hz : ∀ j ∉ range (n+1), Q.amount L w f j - Q.amount L w g j = 0 := by
    intro j hj
    rw [mem_range] at hj
    rw [amount,amount,show g = _ from rfl,Q.slice_residual,ite_eq_right (by omega),sub_self]
  have hu := he.unique (hasSum_sum_of_ne_finset_zero hz)
  have hh : ‖f‖ - ‖g‖ = ∑ j ∈ range (n+1), Q.amount L w f j := by
    refine hu.trans (sum_congr rfl fun j hj => ?_)
    rw [mem_range] at hj
    simp only [amount,g,Q.slice_residual,ite_eq_left (Nat.le_of_lt_succ hj),map_zero,
      norm_zero,mul_zero,sub_zero]
  rw [← hh,sub_sub_cancel]

theorem tendsto (f : E) :
    Tendsto (fun n => Q.localize (L.box n) f) atTop (𝓝 f) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (h.sum f).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hs := (tendsto_const_nhds (x := ‖f‖)).sub ht
  rw [sub_self] at hs
  refine hs.congr fun n => ?_
  rw [dist_eq_norm,norm_sub_rev,h.residual]
  rfl

/-- It suffices to read the original cylinder indicators of the law. -/
theorem ext {d : E →L[ℝ] ℝ} (hd : ∀ S x, d (B.word S x) = 0) : d = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  have ht := d.continuous.continuousAt.tendsto.comp (h.tendsto f)
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => ?_)
  change 0 = d (Q.localize (L.box n) f)
  rw [localize_apply,projection,Tests.expand,map_sum]
  exact (sum_eq_zero fun x _ => by rw [map_smul,hd,smul_zero]).symm

theorem control (p : Letters A) (hv : ∀ n, 1 ≤ v n)
    (hw : ∀ n, v n ≤ w (n+1)) : (Q.tower p L).Control v 1 := by
  refine ⟨hv,zero_le_one,fun f N => ?_⟩
  rw [one_mul]
  refine le_trans ?_ (h.finite f (N+1))
  rw [sum_range_succ']
  refine le_add_of_le_of_nonneg (sum_le_sum fun i _ => ?_) (h.nonneg _ _)
  rw [Tower.load,Q.increment,amount]
  exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)

end LayerNorm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Sample
