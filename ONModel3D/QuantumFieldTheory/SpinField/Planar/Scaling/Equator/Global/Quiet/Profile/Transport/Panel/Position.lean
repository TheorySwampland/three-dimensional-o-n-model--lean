module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Wall.Physical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sum over all detector positions costs one velocity
factor and only the number of labels. The clipping cost includes
the magnetic moment and is independent of the dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Posterior Mesh
open Mesh.Height
open Chain.Detector (joint)
open Response.Probe (Sample Bounds normal)
open Equator.Trace.Source.Local.Report (mark mark_square markCost noise_eq noiseCost)
open Selection.Observation.Estimate.Ward
open scoped Classical

variable {I : Type} [Fintype I] {ν : Grid.Law} {r : ℕ} {X : Observable}
    {T : Grid.Table I} {A : Finset Site} {L h a B : ℝ}
    {V : I → Chain.Label → Fin 2 → Observable} {n : ℕ}

open QFTInfra.Foundation
open Detector (picked position factor)
open Equator.Trace.Source.Local
open Chain (MeanAbs)
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Discrete.Change

variable {U : Set (Point 2)} {K M D E w R : ℝ} {s : Spacing} {Z : Stokes.Potential}

def readCost (a B c : ℝ) (n : ℕ) := 2*|energy a B c n|

theorem position_gap (hν : IsFreeBoundaryState betaChi ν)
    (ht : Bounds ν h a B T) (hs : Response.Support.Inside T s h)
    (hh : 0 < h) (hh' : h ≤ 1) (ha : 0 < a) (hB : 1 ≤ B) (hw : 8*h ≤ w)
    (hx : WallTest r X) (hL : 0 < L) (hE : 0 ≤ E) (hK : 0 < K)
    (hA : ∀ i j k, k ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ k (Z i j) x‖ ≤ K)
    (hm : ∀ i, T.pos i ∉ U → Stokes.motion Z (T.pos i) = 0)
    (he : ∀ i, T.pos i ∈ U →
      Endpoint.tv ν T.signal (Response.Support.inner s (T.pos i) w) (cubeWall r) ≤ E)
    (hD : (Fintype.card I:ℝ) ≤ D) (e : Fin n ↪ I × Fin 2) (c : ℝ) :
    |(∑ k, ∫ σ, picked T (Stokes.motion Z) e k σ * X σ ∂ν.toMeasure) -
      (∫ p, position T (Stokes.motion Z) ν e c p * X p.1 ∂(joint ν I).toMeasure)| ≤
      216*K*D*h⁻¹*(L*E+readCost a B c n/L) := by
  have hr : 0 ≤ readCost a B c n := by unfold readCost; positivity
  rw [wall_difference (Report.finite ht hh ha hB) hx]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : I, ∑ _j : Chain.Label, 36*K*(h⁻¹*(L*E+readCost a B c n/L)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      by_cases hu : T.pos i ∈ U
      · refine mul_le_mul (Rigid.Special.WallFilter.Score.factor_bound hK hA i j)
          ((physical hν ht hs hh hh' ha hB hw hx hL i j e c (he i hu)).trans ?_)
          (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two) hL.le)) (by positivity)
      · have hzero : factor T (Stokes.motion Z) i j = 0 := by simp [factor,hm i hu,Chain.value]
        rw [hzero,abs_zero,zero_mul]
        positivity
    _ = 216*K*(Fintype.card I:ℝ)*h⁻¹*(L*E+readCost a B c n/L) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Chain.Label,Fintype.card_prod,
        Fintype.card_fin]
      push_cast
      ring
    _ ≤ _ := by gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
