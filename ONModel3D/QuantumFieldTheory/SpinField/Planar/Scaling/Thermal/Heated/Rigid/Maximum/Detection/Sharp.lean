module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe.Dipole

/-! At the primary maximum a bounded test survives truncation at a fixed fraction of the price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open scoped Topology

variable {β C B N D δ ε : ℝ} {μ : Collision.State} {a b x y z : Site}
    {R r T n J k : ℕ} {l : Observable → ℝ}

def gain (k : ℕ) := (2 * (k:ℝ))^(95/32:ℝ)

theorem gain_pos (hk : 0 < k) : 0 < gain k := by unfold gain; positivity

theorem Peak.multiple (h : Peak β μ a b n J R N) (hR : 0 < R) (hk : 1 ≤ k) (hj : k ≤ J) :
    Strong β 128 (outer μ (dipole a b)) (k*R) (N * gain k) := by
  have ht := h.price 0 (mem_box_norm.mpr (by rw [norm_zero]; positivity)) (k*R)
    (h.low.trans (Nat.le_mul_of_pos_left _ hk)) (Nat.mul_le_mul_right R hj)
  rw [sub_zero,sub_zero,Nat.cast_mul,
    mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hR : (0:ℝ) < R).ne'] at ht
  exact ht

private theorem remainder (hN : 0 ≤ N) (hk : 0 < k) :
    ((1:ℝ)/32 * (k:ℝ)^(-(95/32:ℝ))) * (N * gain k) ≤ N/4 := by
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hp : (2:ℝ)^(95/32:ℝ) ≤ 8 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by norm_num : (95:ℝ)/32 ≤ 3)).trans_eq ?_
    norm_num [Real.rpow_ofNat]
  rw [gain,Real.mul_rpow zero_le_two hk'.le,Real.rpow_neg hk'.le]
  calc
    _ = (2:ℝ)^(95/32:ℝ) * (N/32) := by field_simp
    _ ≤ 8 * (N/32) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by ring

theorem test_fails :
    ∃ K : ℕ, 48 ≤ K ∧ ∃ ε > (0:ℝ), ∀ᶠ R : ℕ in atTop, ∀ β μ a b n J N,
      Peak β μ a b n J R N → K ≤ J →
        ¬ Tested (outer μ (dipole a b)) R (ε * (N * gain 48)) := by
  obtain ⟨t,k,M,ht,hk,hM,hm⟩ := Truncate.norm_bound (by norm_num : (0:ℝ) < 1/32)
  have ha := gain_pos (by decide : 0 < (48:ℕ))
  let ε := (4*M*gain 48)⁻¹
  refine ⟨max 48 k,le_max_left ..,ε,by unfold ε; positivity,?_⟩
  filter_upwards [eventually_ge_atTop t] with R hR β μ a b n J N h hJ hf
  have hj := (le_max_right ..).trans hJ
  have hn := h.positive
  have hK : 0 < k := by omega
  have hv := hm _ _ h.row _ _ h.reader R _ _ hR (Nat.mul_le_mul_right _ hj)
    (mul_pos hn (gain_pos hK)).le hf (h.multiple (by omega) hK hj)
  apply h.sharp
  refine hv.weaken ?_
  have he : M * (ε * (N * gain 48)) = N/4 := by unfold ε; field_simp
  rw [he]
  linarith only [remainder hn.le hK]

theorem detected_mean :
    ∃ K : ℕ, 48 ≤ K ∧ ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧
    ∀ᶠ R : ℕ in atTop, ∀ β μ a b n J N, Peak β μ a b n J R N → K ≤ J →
      (R:ℝ) * m β ≤ θ → ¬Panel.Small β μ (dipole a b) (12*R) (N * gain 48) δ := by
  obtain ⟨K,hK,ε,hε,he⟩ := test_fails
  obtain ⟨δ,θ,hδ,hθ,h⟩ := Truncate.Probe.tested_dipole (by decide : 6 ≤ 128) hε
  refine ⟨K,hK,δ,θ,hδ,hθ,?_⟩
  filter_upwards [he,h,eventually_ge_atTop 1] with R hr hs hR β μ a b n J N hp hj hm hl
  have hu := hK.trans hj
  exact hr _ _ _ _ _ _ _ hp hj (hs _ _ hp.row _ _ _ hp.pos
    (mul_pos hp.positive (gain_pos (by decide : 0 < (48:ℕ))))
    (hp.reader.resize (Nat.mul_le_mul_right _ hu)) (hp.multiple hR (by decide) hu) hm hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum
end
