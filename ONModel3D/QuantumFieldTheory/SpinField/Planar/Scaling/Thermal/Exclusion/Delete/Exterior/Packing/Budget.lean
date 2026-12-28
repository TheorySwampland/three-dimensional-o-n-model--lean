module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Profile

/-! The integral of the common majorant grows at most linearly with
the number of insertions. It controls the cost of the next center on
the entire allowed domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

open MeasureTheory Module
open scoped Classical ENNReal

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {ν : Measure E}
    {B c : ℝ} {S : Finset E}

def Budget (ν : Measure E) (S : Finset E) (B : ℝ) : Prop :=
  ∃ f : E → ℝ, Covers S f ∧ Integrable f ν ∧ (∫ z, f z ∂ν) ≤ B * (S.card+1)

theorem Budget.empty [IsFiniteMeasure ν] (hB : ν.real Set.univ ≤ B) :
    Budget ν ∅ B := by
  refine ⟨fun _ => 1,⟨fun _ => le_rfl,by simp⟩,integrable_const _,?_⟩
  simpa only [integral_const,Finset.card_empty,Nat.cast_zero,zero_add,smul_eq_mul,mul_one] using hB

theorem Budget.gap (h : Budget ν S B) (hc : 0 < c) (hu : c ≤ 1) :
    (∫⁻ y, if Admits c S y then ENNReal.ofReal (weight (Packing.gap S y)) else 0 ∂ν) ≤
      ENNReal.ofReal ((c⁻¹)^3 * (B * (S.card+1))) := by
  obtain ⟨f,hf,hi,hb⟩ := h
  let g (y : E) := (c⁻¹)^3 * f y
  have hg (y) : 0 ≤ g y := mul_nonneg (by positivity) (zero_le_one.trans (hf.base y))
  have h' : Integrable g ν := hi.const_mul _
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal
    (show (∫ y, g y ∂ν) ≤ _ by
      unfold g
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hb (by positivity)))
  rw [ofReal_integral_eq_lintegral_ofReal h' (.of_forall hg)]
  refine lintegral_mono fun y => ?_
  split
  · rename_i hy
    exact ENNReal.ofReal_le_ofReal (hf.price hc hu hy)
  exact bot_le

section Extend

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure]
    {ν : Measure F} {S : Finset F} {y : F}

theorem Budget.insert (h : Budget ν S B) (hd : finrank ℝ F = 3) (hm : ν ≤ μ)
    (hc : 0 < c) (hu : c ≤ 1) (hB : cost μ c ≤ B) (hy : Admits c S y) :
    Budget ν (insert y S) B := by
  obtain ⟨f,hf,hi,hb⟩ := h
  have hr := gap_pos (hy.new hc)
  have ht := bump_integrable (μ := μ) hd c hr y
  have hv := ht.mono_measure hm
  refine ⟨_,hf.insert hc hu hy,hi.add hv,?_⟩
  rw [integral_add hi hv,Finset.card_insert_of_notMem (hy.new hc),Nat.cast_add,Nat.cast_one]
  have hg := (integral_mono_measure hm
    (.of_forall fun _ => bump_nonneg hc hr dist_nonneg) ht).trans
      ((bump_cost hd c hr y).trans_le hB)
  exact (add_le_add hb hg).trans_eq (by ring)

end Extend

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing
