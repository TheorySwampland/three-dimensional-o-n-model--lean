module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Time.Short
import Mathlib.Tactic.Linarith

/-! Compare both tensors to the tensor at the exact shared
short-wall time. The price is paid there in the cubic unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report.External
open Rigid.Special.WallFilter
open Selection.Network.Eliminate.Origin.Cap
open Selection.Observation.Estimate.Discrete (Raw)
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change.Coarse (trajectory)
open Equator.Peak.Wall (terminal tendsto_terminal)
open Selection.Speed (error)
open Real (exp log)
open Linear (Entries)
open scoped Topology

variable {i : Fin 3} {n : ℕ} {x : Point 2}
variable {ν : Grid.Law} {α κ A β P c C ρ D ξ K ε : ℝ} {k : ℕ} {V : ℝ → Raw}

private theorem entries_of_bulk {U : Raw} (h : ∀ i j, IsBoundedObservable (fun σ => U σ i j))
    (hs : ∀ i j, DependsOn (fun σ => U σ i j) (box n : Set Site))
    (hd : Change.bulk U n ≤ D) : Entries n U D := by
  refine ⟨h,hs,fun i j => le_trans ?_ hd⟩
  rw [Change.bulk]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hj := Finset.single_le_sum (f := fun j => prediction (fun σ => U σ i j) n)
    (fun _ _ => prediction_nonneg ..) (Finset.mem_univ j)
  exact hj.trans (Finset.single_le_sum (f := fun i => ∑ j, prediction (fun σ => U σ i j) n)
    (fun _ _ => Finset.sum_nonneg fun _ _ => prediction_nonneg ..) (Finset.mem_univ i))

private theorem delta {U V : Raw} {B C : ℝ} (hU : Entries n U B) (hV : Entries n V C)
    (h : 16 * Change.total (U-V) n ≤ D) : Entries n (U-V) D := by
  refine entries_of_bulk (fun i j => (hU.bounded i j).sub (hV.bounded i j))
    (fun i j σ τ e => congrArg₂ (· - ·) (hU.support i j e) (hV.support i j e)) ?_
  have hn : 0 ≤ Change.bulk (U-V) n := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => prediction_nonneg ..)
  linarith only [h,hn,Change.bulk_le_total (U-V) n]

theorem short_difference (hp : Parameters α κ) (hξ : 0 < ξ) (hξ' : ξ < 1)
    (hδ : ξ < 1/200 * (α/20) * κ) (hI : Change.Interval V α κ ξ)
    (hb : ∀ᶠ t : ℝ in atTop, ∀ u : ℝ, error ξ t ≤ u →
      let n := ⌊u * exp t⌋₊
      Entries n (V t) (Change.bulk (V t) n))
    (D : ℝ) (hD : 0 < D) (hK : 0 < K) :
    ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, |s-t| ≤ t^ξ/2 →
      Entries (inner (terminal s)) (V s - V t) (error ξ t ^ K / D) := by
  obtain ⟨ε,hε,hi⟩ := hI 1 one_pos
  have ht : Tendsto (fun t : ℝ => t/2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have hu := eventually_forall_ge_atTop.mpr (hi.and (hb.and
    ((tendsto_rpow_atTop hξ).eventually_ge_atTop (2*log 256))))
  filter_upwards [hi,hb,Change.late hξ' 1,ht.eventually hu,report_small hp hξ hδ hε D hK,
    (tendsto_rpow_atTop hξ).eventually_ge_atTop (2*log 256),
    eventually_ge_atTop (0:ℝ)] with t hi' hb' hl hq hd hlog ht₀ s hs
  have hs' : t/2 ≤ s := by linarith only [hl,(abs_le.mp hs).1,ht₀]
  obtain ⟨hj,hb'',hlog'⟩ := hq s hs'
  let p := s-log 256
  have hp' : t/2 ≤ p := by unfold p; linarith only [hlog,hl,(abs_le.mp hs).1]
  have hp₀ : 0 ≤ p := by linarith
  have h₁ : |p-t| ≤ 1*t^ξ := by
    unfold p
    refine abs_le.mpr ⟨by linarith [(abs_le.mp hs).1],?_⟩
    linarith [(abs_le.mp hs).2,
      Real.log_nonneg (by norm_num : (1:ℝ) ≤ 256)]
  have h₂ : |p-s| ≤ 1*s^ξ := by
    unfold p
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 256))]
    linarith only [hlog',Real.log_nonneg (by norm_num : (1:ℝ) ≤ 256)]
  have hP := (hq p hp').2.1 1 (Selection.Speed.error_le_one hp₀ _)
  rw [one_mul] at hP
  have hU := hb' (exp (p-t)) (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp h₁).1]))
  have hW := hb'' (exp (p-s)) (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp h₂).1]))
  rw [← Real.exp_add,sub_add_cancel] at hU hW
  have ha := delta hW hP (hj p h₂)
  have hb₀ := delta hU hP (hi' p h₁)
  rw [← terminal_inner]
  change Entries (terminal p) _ _
  rw [show V s - V t = (V s - V p) - (V t - V p) by abel]
  refine ⟨fun i j => (ha.bounded i j).sub (hb₀.bounded i j),
    fun i j σ τ e => congrArg₂ (· - ·) (ha.support i j e) (hb₀.support i j e),?_⟩
  intro i j
  refine (mul_le_mul_of_nonneg_left
    (Change.predict_sub (ha.bounded i j) (hb₀.bounded i j) _) (by positivity :
      0 ≤ (terminal p:ℝ)^3)).trans ?_
  rw [mul_add]
  refine (add_le_add (ha.price i j) (hb₀.price i j)).trans ?_
  rw [le_div_iff₀' hD,mul_add]
  linarith only [hd s hs',hd t (by linarith)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
