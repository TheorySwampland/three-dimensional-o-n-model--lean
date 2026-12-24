module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.TransverseCurl
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.ShiftDerivativeLimit

/-! Tables of convergent families of vector tests. Their masses stay bounded, the
masses of their increments vanish, and their inner products converge to the inner
product of the limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.Transverse

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (testMul testMul_apply)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)
open scoped Topology

variable {u w : Fin 3 → RealTest} {v : Scale → Fin 3 → RealTest}

theorem eventually_one_le : ∀ᶠ r : Scale in atTop, 1 ≤ r.val :=
  eventually_ge_atTop (⟨1, zero_lt_one⟩ : Scale)

/-- Inner products of tables of fixed tests are Riemann sums. -/
theorem tendsto_weightPair (hu : Compact u) (hw : Compact w) :
    Tendsto (fun r : Scale => weightPair (weight r u hu) (weight r w hw)) atTop (𝓝 (dot u w)) := by
  simp only [weightPair_eq]
  refine tendsto_finsetSum _ fun i _ => ?_
  have h := tendsto_bond_sum i (testMul (u i) (w i))
  simpa only [testMul_apply] using h

/-- The increment of a test over one lattice spacing. -/
def step (r : Scale) (l : Fin 3) (f : RealTest) : RealTest :=
  shiftProbe (r.val⁻¹ • (Pi.single l 1 : Point 2)) f - f

theorem compact_step (hu : Compact u) (r : Scale) (l : Fin 3) :
    Compact fun i => step r l (u i) := fun i => compact_sub (compact_shift (hu i) _) (hu i)

theorem sampleNorm_step_le {r : Scale} (hr : 1 ≤ r.val) (l : Fin 3) (f : RealTest) :
    sampleNorm (step r l f) ≤ 10 * sampleNorm f := by
  have hz : ‖r.val⁻¹ • (Pi.single l 1 : Point 2)‖ ≤ 1 := by
    rw [norm_smul, Pi.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (inv_nonneg.mpr r.property.le)]
    exact inv_le_one_of_one_le₀ hr
  have h := map_sub_le_add sampleNorm (shiftProbe (r.val⁻¹ • (Pi.single l 1 : Point 2)) f) f
  have h1 := sampleNorm_shift_le hz f
  rw [step]
  linarith only [h, h1]

theorem tendsto_step (l : Fin 3) (f : RealTest) :
    Tendsto (fun r : Scale => sampleNorm (step r l f)) atTop (𝓝 0) := by
  have hz : Tendsto (fun r : Scale => -(r.val⁻¹ • (Pi.single l 1 : Point 2))) atTop (𝓝 0) := by
    have hr : Tendsto (fun r : Scale => r.val) atTop atTop := tendsto_Ioi_atTop.mp tendsto_id
    have h := (hr.inv_tendsto_atTop.smul_const (Pi.single l 1 : Point 2)).neg
    rw [zero_smul, neg_zero] at h
    exact h
  have hc : Tendsto (fun z : Point 2 => shiftProbe (-z) f) (𝓝 0) (𝓝 f) := by
    have h := (Wick.continuous_real_shift f).tendsto 0
    have he : f.compSubConstCLM ℝ (-(0 : Point 2)) = f := by
      ext y
      simp
    rwa [he] at h
  have h := (continuous_sampleNorm.tendsto 0).comp ((tendsto_sub_nhds_zero_iff.mpr hc).comp hz)
  rw [map_zero] at h
  refine h.congr fun r => ?_
  simp only [Function.comp_apply, neg_neg, step]

theorem total_le {r : Scale} (hr : 1 ≤ r.val) (hu : Compact u) :
    total (weight r u hu) ≤ 9 * sampleConstant * ∑ i, sampleNorm (u i) * sampleNorm (u i) := by
  rw [total_eq]
  exact (le_abs_self _).trans (abs_weightPair_le hr hu hu)

variable (hv : ∀ r, Compact (v r))
  (h : ∀ i, Tendsto (fun r => sampleNorm (v r i - u i)) atTop (𝓝 0))

include h

theorem exists_total_bound : ∃ K : ℝ, ∀ᶠ r in atTop, total (weight r (v r) (hv r)) ≤ K := by
  refine ⟨9 * sampleConstant * ∑ i, (1 + sampleNorm (u i)) * (1 + sampleNorm (u i)), ?_⟩
  have h1 : ∀ᶠ r in atTop, ∀ i, sampleNorm (v r i - u i) ≤ 1 :=
    eventually_all.mpr fun i => (h i).eventually_le_const zero_lt_one
  filter_upwards [eventually_one_le, h1] with r hr hs
  refine (total_le hr (hv r)).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => ?_) (mul_nonneg (by norm_num) sampleConstant_pos.le))
  have hb : sampleNorm (v r i) ≤ 1 + sampleNorm (u i) := by
    have := map_add_le_add sampleNorm (v r i - u i) (u i)
    rw [sub_add_cancel] at this
    linarith only [this, hs i]
  exact mul_le_mul hb hb (apply_nonneg _ _) (add_nonneg zero_le_one (apply_nonneg _ _))

theorem tendsto_sampleNorm_step (i l : Fin 3) :
    Tendsto (fun r => sampleNorm (step r l (v r i))) atTop (𝓝 0) := by
  have ht := ((h i).const_mul 10).add (tendsto_step l (u i))
  rw [mul_zero, zero_add] at ht
  refine squeeze_zero' (.of_forall fun r => apply_nonneg _ _) ?_ ht
  filter_upwards [eventually_one_le] with r hr
  have he : step r l (v r i) = step r l (v r i - u i) + step r l (u i) := by
    ext y
    simp only [step, sub_apply, add_apply, shiftProbe_apply]
    ring
  rw [he]
  exact (map_add_le_add _ _ _).trans (add_le_add_left (sampleNorm_step_le hr l _) _)

theorem tendsto_slopeTotal :
    Tendsto (fun r => slopeTotal (weight r (v r) (hv r))) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ fun l (_ : l ∈ (Finset.univ : Finset (Fin 3))) =>
    (tendsto_finsetSum Finset.univ fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
      (tendsto_sampleNorm_step h i l).mul (tendsto_sampleNorm_step h i l)).const_mul
        (9 * sampleConstant)
  simp only [mul_zero, Finset.sum_const_zero] at ht
  refine squeeze_zero' (.of_forall fun r => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun l _ => mass_nonneg _) ?_ ht
  filter_upwards [eventually_one_le] with r hr
  rw [slopeTotal, Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  refine le_trans (le_of_eq ?_) (total_le hr (compact_step (hv r) r l))
  exact Finset.sum_congr rfl fun i _ => congrArg mass
    (increment_weight r (hv r) l (compact_step (hv r) r l) i)

theorem tendsto_weightPair_family (hu : Compact u) (hw : Compact w) :
    Tendsto (fun r => weightPair (weight r (v r) (hv r)) (weight r w hw)) atTop
      (𝓝 (dot u w)) := by
  have hd (r : Scale) : Compact (v r - u) := fun i => compact_sub (hv r i) (hu i)
  have h0 : Tendsto (fun r => weightPair (weight r (v r - u) (hd r)) (weight r w hw)) atTop
      (𝓝 0) := by
    have ht := (tendsto_finsetSum Finset.univ fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
      (h i).mul_const (sampleNorm (w i))).const_mul (9 * sampleConstant)
    simp only [zero_mul, Finset.sum_const_zero, mul_zero] at ht
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_one_le] with r hr
    exact abs_weightPair_le hr (hd r) hw
  have ha := h0.add (tendsto_weightPair hu hw)
  rw [zero_add] at ha
  refine ha.congr fun r => ?_
  rw [weight_sub r (hv r) hu, weightPair, weightPair, weightPair, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, Finsupp.sum_sub_index fun x s t => sub_mul s t _, sub_add_cancel]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.Transverse
end
