module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment.Difference

/-! The first positive dyadic time removes a possible zero endpoint
in the signed Hausdorff test. This only requires bounded variation
before the shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Filter MeasureTheory
open Reheat.Reconstruction
open Reheat.Reconstruction.Moment (step variation total Regular)
open scoped Topology

variable {s t : ℕ → ℝ} {c D : ℝ}

theorem shift_step (he : ∀ j, t j = c * s (j+1)) (j k : ℕ) :
    step t j k = c * step s (j+1) k := by
  induction k generalizing j with
  | zero => exact he j
  | succ k ih => rw [Moment.next,Moment.next,ih,ih,mul_sub]

theorem shift_variation (hc : 0 ≤ c) (he : ∀ j, t j = c * s (j+1)) (n j k : ℕ) :
    variation t n j k = c * variation s n (j+1) k := by
  induction n generalizing j k with
  | zero => rw [variation,variation,shift_step he,abs_mul,abs_of_nonneg hc]
  | succ n ih => rw [variation,variation,ih,ih,mul_add]

theorem first_limit (hs : Moment.Bounded s D) : Tendsto (step s 1) atTop (𝓝 0) := by
  have hn (j k : ℕ) : 0 ≤ total s j k := (abs_nonneg _).trans (hs.bounds j k).1
  have ha : Antitone (total s 0) := antitone_nat_of_succ_le fun k => by
    rw [hs.next]; exact sub_le_self _ (hn _ _)
  have ht := tendsto_atTop_ciInf ha ⟨0,Set.forall_mem_range.mpr (hn 0)⟩
  have hm := ht.sub (ht.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at hm
  refine squeeze_zero_norm (fun k => ?_) hm
  rw [Real.norm_eq_abs,Function.comp_apply,hs.next,sub_sub_cancel]
  exact (hs.bounds 1 k).1

theorem shift_regular (hs : Moment.Bounded s D) (hc : 0 ≤ c) (he : ∀ j, t j = c * s (j+1)) :
    Regular t (c*D) := by
  constructor
  · intro n
    rw [shift_variation hc he]
    exact mul_le_mul_of_nonneg_left (hs.all _ _ _) hc
  have ht := (first_limit hs).const_mul c
  rw [mul_zero] at ht
  exact ht.congr fun k => (shift_step he 0 k).symm

theorem mono {B : ℝ} (hs : Regular s D) (hb : D ≤ B) : Regular s B :=
  ⟨fun n => (hs.1 n).trans hb,hs.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
