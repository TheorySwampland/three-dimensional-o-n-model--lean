module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Resolution

/-! The bottom component of a nonzero positive charged vector is a
strictly positive multiple of the ground state. Renormalized radial
steps select that component even in the presence of infinitely many
higher modes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed (prediction IsBoundedObservable)
open Stress.Fixed.Shell (mirror mirror_nonneg Transfers)
open NonGaussian (betaChi)
open Wall (Observable)
open Mixing (factor distance factor_pos cast_distance distance_le)
open scoped Topology

open Selection.Threshold (Fiber level)
open Mixing (Component multiplier multiplier_pos SimpleBottom Resolution)
open scoped InnerProductSpace

variable {P : Fiber} {χ : P.Charge}

def offset (x : Component P χ) (j : ℕ) : Component P χ where
  mode e := multiplier j e • x.mode e
  eigen e := (level P.heat e).smul_mem _ (x.eigen e)
  own e := by rw [map_smul,x.own]
  state k := x.state (k+j)
  expansion k := by
    have h (e) : multiplier (k+j) e = multiplier k e * multiplier j e := by
      rw [multiplier,multiplier,multiplier,pow_add,Real.mul_rpow (by positivity) (by positivity)]
    simp_rw [smul_smul, ← h]
    exact x.expansion _

theorem offset_norm (x : Component P χ) (hd : 0 ≤ P.bottom χ) (j : ℕ) :
    ‖(offset x j).state 0‖ ≤ ‖x.state 0‖ := by
  change ‖x.state (0+j)‖ ≤ _
  rw [zero_add]
  refine (norm_step x j).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  exact (Mixing.multiplier_mono j hd).trans_eq (by simp [multiplier])

theorem chosen (x : Component P χ) (h : SimpleBottom P χ)
    (hp : x.state 0 ∈ P.positive) (ho : P.project χ (x.state 0) = x.state 0)
    (hn : x.state 0 ≠ 0) :
    ∃ c > (0 : ℝ), x.mode (P.bottom χ) = c • P.ground χ := by
  obtain ⟨c,hc⟩ := h _ (x.eigen _) (x.own _)
  have hlim : Tendsto (fun S : Finset ℝ => ∑ e ∈ S, x.mode e)
      atTop (𝓝 (x.state 0)) := x.initial
  have he : ⟪x.state 0,P.ground χ⟫_ℝ = c := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (hlim.inner (𝕜 := ℝ) (tendsto_const_nhds (x := P.ground χ))) tendsto_const_nhds ?_
    filter_upwards [eventually_ge_atTop ({P.bottom χ} : Finset ℝ)] with S hs
    rw [sum_inner,Finset.sum_eq_single_of_mem _ (hs (Finset.mem_singleton_self _)),hc,
      real_inner_smul_left, real_inner_self_eq_norm_sq, P.unit,one_pow,mul_one]
    exact fun e _ hne => Mixing.distinct (x.eigen e) (P.eigen χ) hne
  have hg := P.strict χ _ hp (by rwa [ho])
  rw [ho,he] at hg
  exact ⟨c,hg,hc⟩

theorem ground_limit (x : Component P χ) :
    Tendsto (fun k => (((2:ℝ)^k)^(P.bottom χ)) • x.state k) atTop
      (𝓝 (x.mode (P.bottom χ))) := by
  obtain ⟨α,hα⟩ := Mixing.exists_gap P χ
  have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr hα.strict)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))).mul_const ‖x.state 0‖
  rw [zero_mul] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually_lt_const hε] with k hk
  let a := ((2:ℝ)^k)^(P.bottom χ)
  have ha : 0 < a := by unfold a; positivity
  have he : a * multiplier k (P.bottom χ) = 1 := by
    unfold a multiplier
    rw [← Real.rpow_add (by positivity),add_neg_cancel,Real.rpow_zero]
  have hc : a * multiplier k α = ((2:ℝ)^k)^(-(α-P.bottom χ)) := by
    unfold a multiplier
    rw [← Real.rpow_add (by positivity)]
    ring_nf
  have hu := mul_le_mul_of_nonneg_left (x.tail hα k) ha.le
  rw [← mul_assoc a, hc, ← Real.norm_of_nonneg ha.le, ← norm_smul,smul_sub,
    smul_smul,he,one_smul] at hu
  rw [dist_eq_norm]
  exact hu.trans_lt hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
