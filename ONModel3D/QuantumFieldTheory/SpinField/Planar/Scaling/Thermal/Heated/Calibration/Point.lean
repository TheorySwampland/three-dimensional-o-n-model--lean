module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor.Row
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Geometry
import Mathlib.Algebra.Order.Floor.Semifield

/-! Select the displacement on the original mesh. The outer box
is chosen at fixed tolerance, and the inner box is then chosen
using only the critical realization. The limit is a distinct pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open Dose (OneArm Forest)
open Stress (position)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ}
    {q y Δ ε : ℝ} {u : ℕ → ℕ} {P Q : FieldLaw 2}

theorem points (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hT : Tendsto T atTop atTop) (hy : 0 < y) (hr : Ratio T u y)
    (ha : OneArm ν) (hf : ∀ᶠ M in atTop, Forest ν T M) (hq : 0 ≤ q)
    (h : HeatedLimit ν S p T q u Q P) (hd : Scales Q Δ) (hΔ : Δ < 3/2)
    (hε : 0 < ε) :
    ∃ b > (0:ℕ), ∀ᶠ i in atTop, ∃ d ∈ box (u i), d ∉ box (u i / b) ∧
      (1-ε) * twoPoint ν d < twoPoint (Reheat.row T q (u i)) d := by
  have hu := h.strict.tendsto_atTop
  obtain ⟨δ,hδ,hh⟩ := Dose.whole_uniform hν hT ha hf (show 0 < ε/4 by positivity)
  obtain ⟨a,ha',hs⟩ := Dose.rescale hT hu hy hr hq hδ
  have ha₀ := zero_lt_one.trans ha'
  obtain ⟨b,hb,hb'⟩ := Dose.small_box hν hS hp hu h.critical.1 hd hΔ ha₀
    (by norm_num : (0:ℝ) < 1/2)
  have hv : Tendsto (fun i => u i / a) atTop atTop := (Nat.tendsto_div_const_atTop ha₀.ne').comp hu
  refine ⟨b,ha₀.trans hb,?_⟩
  filter_upwards [hs,hb',hv.eventually hh,hv.eventually_gt_atTop 0,
    Reheat.eventually_band hT hq hu] with i hi hi' hj hj' hβ
  obtain ⟨s,hs,he⟩ := hi q ⟨hq,le_rfl⟩
  have hw := hj s hs
  rw [Reheat.row,← he] at hw
  obtain ⟨d,hd,hout,hgood⟩ := good hν (Length.in_band hβ) hj'
    (Nat.div_le_div_left hb.le ha₀) hε hi' hw
  exact ⟨d,Cut.box_subset (Nat.div_le_self _ _) hd,hout,hgood⟩

theorem extract {b : ℕ} (hb : 0 < b) (hu : Tendsto u atTop atTop) (hu' : ∀ i, 0 < u i)
    {F : ℕ → Site → Prop} (h : ∀ᶠ i in atTop,
      ∃ d ∈ box (u i), d ∉ box (u i / b) ∧ F i d) :
    ∃ (k : ℕ → ℕ) (d : ℕ → Site) (X : Point 2), StrictMono k ∧ X ≠ 0 ∧
      Tendsto (fun i => position (reciprocal (u (k i)) (hu' (k i))) (d i)) atTop (𝓝 X) ∧
      ∀ i, F (k i) (d i) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let a (j : ℕ) := j+N
  have ha : StrictMono a := strictMono_id.add_const N
  choose d hd hout hf using fun j => hN (a j) (Nat.le_add_left _ _)
  let x (j) := position (reciprocal (u (a j)) (hu' (a j))) (d j)
  have he (j) : ‖x j‖ = ‖d j‖ / (u (a j) : ℝ) := by
    rw [div_eq_inv_mul]
    exact norm_sample_site _ _
  have hx (j) : x j ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,he,div_le_one (Nat.cast_pos.mpr (hu' _))]
    exact mem_box_norm.mp (hd j)
  obtain ⟨X,_,k,hk,hl⟩ := (isCompact_closedBall _ _).tendsto_subseq hx
  refine ⟨a ∘ k,d ∘ k,X,ha.comp hk,?_,hl,fun i => hf (k i)⟩
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have hr : Tendsto (fun i => ((u i / b : ℕ) : ℝ) / u i) atTop (𝓝 (b : ℝ)⁻¹) := by
    simpa only [Function.comp_def,inv_mul_eq_div,Nat.floor_div_eq_div] using
      (tendsto_nat_floor_mul_div_atTop (inv_nonneg.mpr hb'.le)).comp
        (tendsto_natCast_atTop_atTop.comp hu)
  apply norm_pos_iff.mp
  refine (inv_pos.mpr hb').trans_le (le_of_tendsto_of_tendsto
    (hr.comp (ha.comp hk).tendsto_atTop) hl.norm ?_)
  refine Eventually.of_forall fun i => ?_
  simp only [Function.comp_apply,he]
  exact div_le_div_of_nonneg_right
    (not_le.mp (fun hle => hout (k i) (mem_box_norm.mpr hle))).le (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration
