module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.WardSpecial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer the derivative from a contour cutoff to the analytic
current. On each open set this identifies weak and pointwise conservation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance

open Filter MeasureTheory Set
open QFTInfra.Foundation (Point Config)
open QFTInfra.CFT (axis)
open Planar.Stress (Tensor)
open Planar.Stress.Fixed.Construction.Response (transpose_integrable)
open Planar.Stress.WardFlux.Single (Killing)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge density enlarge)
open scoped ContDiff Topology

variable {T : Point 2 → Tensor} {V : Point 2 → Point 2} {χ : Point 2 → ℝ}
    {U : Set (Point 2)} {m : ℕ} {z : Config 2 m}

def row (T : Point 2 → Tensor) (V : Point 2 → Point 2) (i : Fin 3) (x : Point 2) :=
  ∑ j, V x j * T x i j

def divergence (T : Point 2 → Tensor) (V : Point 2 → Point 2) (x : Point 2) :=
  ∑ i, fderiv ℝ (row T V i) x (QFTInfra.CFT.axis i)

def Regular (T : Point 2 → Tensor) (V : Point 2 → Point 2) (U : Set (Point 2)) :=
  ∀ i, AnalyticOnNhd ℝ (row T V i) U

theorem Regular.div (h : Regular T V U) :
    AnalyticOnNhd ℝ (divergence T V) U := by
  intro x hx
  unfold divergence
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact ((ContinuousLinearMap.apply ℝ ℝ (QFTInfra.CFT.axis i : Point 2)).analyticAt _).comp (h i x hx).fderiv

theorem Regular.transpose (h : Regular T V U) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) :
    charge T V χ = -(∫ x, χ x • divergence T V x) := by
  have hp (i) := transpose_integrable (F := row T V i) (QFTInfra.CFT.axis i) hχ hc
    (fun x hx => (h i x (hs hx)).contDiffAt)
  have hd (x) : density T V χ x = ∑ i, row T V i x * fderiv ℝ χ x (QFTInfra.CFT.axis i) := by
    simp only [density,row,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have he (x) : χ x • divergence T V x = ∑ i, fderiv ℝ (row T V i) x (QFTInfra.CFT.axis i) * χ x := by
    rw [smul_eq_mul,mul_comm,divergence,Finset.sum_mul]
  simp only [charge,hd,he]
  rw [integral_finsetSum _ (fun i _ => (hp i).1),
    integral_finsetSum _ (fun i _ => (hp i).2.1),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (hp i).2.2

theorem weak (ho : IsOpen U) (h : Regular T V U)
    (hz : ∀ χ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U → charge T V χ = 0) :
    EqOn (divergence T V) (fun _ => 0) U := by
  have hc : ContinuousOn (divergence T V) U := h.div.continuousOn
  have ha : ∀ᵐ x ∂(volume : Measure (Point 2)), x ∈ U → divergence T V x = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hc.locallyIntegrableOn ho.measurableSet)
    intro χ hχ hh hs
    exact neg_eq_zero.mp ((h.transpose hχ hh hs).symm.trans (hz χ hχ hh hs))
  exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' ho.measurableSet).mpr ha)
    ho hc continuousOn_const

theorem strong (h : Regular T V U) (hz : EqOn (divergence T V) (fun _ => 0) U)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) :
    charge T V χ = 0 := by
  have he : (fun x => χ x • divergence T V x) = fun _ => (0:ℝ) := by
    funext x
    by_cases hx : x ∈ tsupport χ
    · rw [hz (hs hx),smul_zero]
    rw [image_eq_zero_of_notMem_tsupport hx,zero_smul]
  rw [h.transpose hχ hc hs,he,integral_zero,neg_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance
end
