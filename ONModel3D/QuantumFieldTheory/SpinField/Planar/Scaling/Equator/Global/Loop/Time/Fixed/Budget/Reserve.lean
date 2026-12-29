module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At fixed aperture the isolated shoulder and the strip are paid by
the positive part retained in the driver. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Solo (signal q)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p x : ℝ}

open Window.Pulse

theorem reserve_bound (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (hu : α < 1/64)
    (hp : p ∈ Ioc (0:ℝ) (1/12)) :
    ∀ᶠ x in atBot, ∃ K : ℝ, 0 ≤ K ∧ ∀ t,
      Weighted α (reserve (entropy ν) x) t ∧
      smooth α (reserve (entropy ν) x) t ≤ K*(1+smooth α (action (entropy ν) p x) t) := by
  obtain ⟨δ,C,hδ,hC,h⟩ := Solo.Side.bound hν ha hu
  obtain ⟨B,hB,hb⟩ := Solo.strip_bound hν ha
  obtain ⟨W,hW,hw⟩ := Contact.unit hν
  filter_upwards [tendsto_exp_atBot.eventually (gt_mem_nhds (lt_min hδ
    (by norm_num : (0:ℝ) < 1/16)))] with x hx
  have h₀ := lt_min_iff.mp hx
  have hx' : exp x ∈ Ioc (0:ℝ) 1 := ⟨exp_pos _,by linarith only [h₀.2]⟩
  let A := B+C*(1+W)
  let D := C*(4096/exp x+1)
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨A+D,add_nonneg hA hD,fun t => ?_⟩
  obtain ⟨he,hm⟩ := h _ ⟨exp_pos x,h₀.1.le⟩ t
  have hX := Solo.strip_weighted hν ha t
  have hr : 0 ≤ smooth α (retained (entropy ν) p) t :=
    smooth_nonneg ha (retained_nonneg hν p) t

  have hF := signal_compare (p := p) hν ha (g := Solo.far (exp x))
    (Solo.far_measurable measurable_const measurable_id)
    (fun _ => Solo.far_bound hx') (fun _ => far_weight hp hx') t
  have hN := signal_compare (p := p) hν ha (g := Solo.near (exp x)) (C := 1)
    (Solo.near_measurable measurable_const measurable_id)
    (fun _ => Solo.near_bound hx') (fun _ hθ => by rw [one_mul]; exact near_weight hp hx' hθ) t
  have hE := mul_le_of_le_one_left (add_nonneg zero_le_one (Solo.arm_nonneg hν ha t))
    (rpow_le_one hx'.1.le hx'.2 (by norm_num : (0:ℝ) ≤ 1/8))
  have hU := hE.trans (add_le_add le_rfl (Prefix.smooth_bound_of hν ha hw t))
  have hV := hm.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hU hF) hN) hC)
  have hc : smooth α (retained (entropy ν) p) t ≤ smooth α (action (entropy ν) p x) t := by
    rw [action_eq hν ha hp.1 h₀.2.le]
    exact (le_add_of_nonneg_right (smooth_nonneg ha
      (Solo.work_positive hν hp.1 h₀.2.le) t)).trans
      (le_add_of_nonneg_right (smooth_nonneg ha (profile_order hν hp.1 h₀.2.le) t))
  refine ⟨hX.add he,?_⟩
  change smooth α (fun u => pairLog (entropy ν) u + Solo.error (entropy ν) (exp x) u) t ≤ _
  rw [Solo.smooth_sum hX he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hc) (add_nonneg hA hD))
  have hh := mul_nonneg hA hr
  unfold A D
  unfold A at hh
  unfold D at hD
  linarith only [hb t,hV,hh,hD]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
