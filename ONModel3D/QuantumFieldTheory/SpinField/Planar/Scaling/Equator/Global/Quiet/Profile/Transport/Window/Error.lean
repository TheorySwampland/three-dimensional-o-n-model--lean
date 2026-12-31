module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Window.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Integral
import Mathlib.Tactic.Ring

/-! Compare the marked cell average with its zero-width
limit in the same prediction norm as the stress reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Equator.Trace.Source.Local.Report.External
open Selection.Observation.Estimate.Discrete.Common
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology ContDiff

variable {ν : Grid.Law} {z : Spacing → Spacing} {n r : ℕ}
    {f : RealTest} {h D : ℝ} {X : Observable} {i : Fin 3} {d : Fin 2}

open Rigid.Special.WallFilter.Score (sum_price)

theorem probeSum_sub (z : Spacing → Spacing) (n : ℕ) (d : Fin 2) (w v : Site → ℝ) :
    probeSum z n d w - probeSum z n d v = probeSum z n d (w-v) := by
  simp only [probeSum,Pi.sub_apply,sub_mul,sub_smul,Finset.sum_sub_distrib,smul_sub]

theorem probeSum_price {C : ℝ} (hr : Room n) (hC : 0 ≤ C)
    (hp : ∀ v ∈ box (3*tiny n), ∀ d, (z (mesh n)).val *
      prediction (shift v (spin d)) (inner n) ≤ C) {w : Site → ℝ} (hD : 0 ≤ D)
    (hw : ∀ v, |w v| ≤ D) (d : Fin 2) :
    prediction (probeSum z n d w) (inner n) ≤ 729*(D*C) := by
  have hn : 0 < n := by have := hr.inner_le; have := hr.inner_pos; omega
  have ht : box (3*tiny n) ⊆ box (3*n) :=
    Cut.box_subset (by have := hr.inner_le; have := hr.fits; omega)
  rw [probeSum,prediction_smul,abs_of_pos (pow_pos (mesh n).property 3)]
  refine (mul_le_mul_of_nonneg_left
    (prediction_finsetSum_le (inner n) _ (fun a =>
      ((coordinate_bounded 0 d).translate a).smul (w a * (z (mesh n)).val)) _)
    (pow_nonneg (mesh n).property.le 3)).trans ?_
  refine le_trans ?_ (sum_price hn (mul_nonneg hD hC) (f := fun _ => D*C) fun _ _ => le_rfl)
  refine mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => mul_nonneg hD hC)))
    (pow_nonneg (mesh n).property.le 3)
  intro v hv
  rw [prediction_smul,abs_mul,abs_of_pos (z (mesh n)).property,mul_assoc]
  exact mul_le_mul (hw v) (hp v hv d)
    (mul_nonneg (z (mesh n)).property.le (prediction_nonneg ..)) hD

def loss (f : RealTest) (h : ℝ) := SchwartzMap.seminorm ℝ 0 7 f * |h| ^ 7

theorem loss_nonneg (f : RealTest) (h : ℝ) : 0 ≤ loss f h :=
  mul_nonneg (apply_nonneg _ _) (by positivity)

theorem unsmooth (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {h : ℝ} {f : RealTest}, Smearing n h → ∀ hf : HasCompactSupport ⇑f, Near f → ∀ d,
        let Y := smoothed z n d f hf h - smoothed z n d f hf 0
        IsBoundedObservable Y ∧ DependsOn Y (box (inner n) : Set Site) ∧
          prediction Y (inner n) ≤ C * loss f h := by
  obtain ⟨C,hC,hp⟩ := spin_price hν
  refine ⟨729*C,by positivity,?_⟩
  filter_upwards [hp] with n hp' z h f hs hf hn d Y
  have ha : |h| ≤ h := (abs_of_pos hs.pos).le
  have hb : |(0:ℝ)| ≤ h := by rw [abs_zero]; exact hs.pos.le
  unfold Y
  rw [hs.sum hf hn ha,hs.sum hf hn hb,probeSum_sub]
  refine ⟨probeSum_bounded ..,probeSum_support hs.room ..,?_⟩
  exact (probeSum_price hs.room hC.le hp' (loss_nonneg f h)
    (fun v => Smoothing.sampled_error _ _ hf h _) d).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
