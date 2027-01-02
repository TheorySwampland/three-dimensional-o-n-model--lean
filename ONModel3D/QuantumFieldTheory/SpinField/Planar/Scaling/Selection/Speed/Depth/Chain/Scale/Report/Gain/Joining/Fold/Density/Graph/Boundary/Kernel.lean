module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Period
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the change of a delayed boundary equation from its static operator. The signed time is taken at each individual rung. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Network
open Chart.Phase (along geometric)
open scoped Topology _root_.Ring

variable {H G W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "Col" => G →L[ℝ] W
local notation "Mtx" => W →L[ℝ] W
local notation "Op" => G →L[ℝ] G
local notation "Act" => (G →L[ℝ] W) →L[ℝ] G →L[ℝ] W

def post : (W →L[ℝ] W) →L[ℝ] (G →L[ℝ] W) →L[ℝ] G →L[ℝ] W :=
  ContinuousLinearMap.compL ℝ G W W

def pre : (G →L[ℝ] G) →L[ℝ] (G →L[ℝ] W) →L[ℝ] G →L[ℝ] W :=
  (ContinuousLinearMap.compL ℝ G G W).flip

section Product

variable {Q A : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup A] [NormedSpace ℝ A]

def pair (L : H →L[ℝ] A →L[ℝ] A) (R : Q →L[ℝ] A →L[ℝ] A) :
    H →L[ℝ] Q →L[ℝ] A →L[ℝ] A :=
  ((ContinuousLinearMap.compL ℝ Q (A →L[ℝ] A) (A →L[ℝ] A)).flip R).comp
    ((ContinuousLinearMap.compL ℝ A A A).comp L)

def gather (Y : ℕ → H →L[ℝ] Q →L[ℝ] A) (x : H) (q : Q) : A := (∑' j, Y j) x q

theorem gather_analytic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {o : V}
    (Y : ℕ → H →L[ℝ] Q →L[ℝ] A)
    {p : V → H} {q : V → Q} (hp : AnalyticAt ℝ p o) (hq : AnalyticAt ℝ q o) :
    AnalyticAt ℝ (fun x => gather Y (p x) (q x)) o :=
  Flow.analytic_apply (compose_layer hp (∑' j, Y j)) hq

theorem gather_sum [CompleteSpace A] (Y : ℕ → H →L[ℝ] Q →L[ℝ] A)
    {u : ℕ → ℝ} (hu : Summable u) (hn : ∀ n, 0 ≤ u n)
    (hb : ∀ n x q, ‖Y n x q‖ ≤ u n * ‖x‖ * ‖q‖) (x : H) (q : Q) :
    HasSum (fun j => Y j x q) (gather Y x q) := by
  have hs := Summable.of_norm_bounded (f := Y) hu
    (fun n => ContinuousLinearMap.opNorm_le_bound₂ (Y n) (hn n) (hb n))
  exact (ContinuousLinearMap.apply ℝ A q).hasSum
    ((ContinuousLinearMap.apply ℝ (Q →L[ℝ] A) x).hasSum hs.hasSum)

end Product

def kernel (θ : ℝ) (n : ℤ) (K : H →L[ℝ] W →L[ℝ] W) :
    H →L[ℝ] Corrections G →L[ℝ] (G →L[ℝ] W) →L[ℝ] G →L[ℝ] W :=
  pair (A := G →L[ℝ] W) (Q := Corrections G) ((post (G := G)).comp K)
    ((pre (W := W)).comp (recover θ n))

theorem kernel_apply (θ : ℝ) (n : ℤ) (K : H →L[ℝ] W →L[ℝ] W)
    (x : H) (q : Corrections G) (z : Col) :
    kernel θ n K x q z = (K x).comp (z.comp (recover θ n q)) := rfl

theorem kernel_bound {θ : ℝ} (hθ : 0 < θ) (n : ℤ) (K : H →L[ℝ] W →L[ℝ] W)
    (x : H) (q : Corrections G) :
    ‖kernel θ n K x q‖ ≤ ‖K‖ * (θ^n.natAbs)⁻¹ * ‖x‖ * ‖q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [kernel_apply]
  refine ((K x).opNorm_comp_le _).trans ?_
  refine (mul_le_mul (K.le_opNorm _)
    ((z.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (recover_norm hθ n q)
      (norm_nonneg z))) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

def Paid (θ : ℝ) (e : ℕ → ℤ) (K : ℕ → H →L[ℝ] W →L[ℝ] W) : Prop :=
  Summable (fun j => ‖K j‖ * (θ^(e j).natAbs)⁻¹)

def delayed (θ : ℝ) (e : ℕ → ℤ) (K : ℕ → H →L[ℝ] W →L[ℝ] W)
    (x : H) (q : Corrections G) : Act :=
  gather (Q := Corrections G) (A := Act) (fun j => kernel θ (e j) (K j)) x q

variable [CompleteSpace W] {θ : ℝ} {e : ℕ → ℤ} {K : ℕ → H →L[ℝ] W →L[ℝ] W}

theorem Paid.apply (h : Paid θ e K) (hθ : 0 < θ) (x : H) (q : Corrections G) (z : Col) :
    HasSum (fun j => (K j x).comp (z.comp (recover θ (e j) q))) (delayed θ e K x q z) := by
  have hs := gather_sum (Q := Corrections G) (A := Act)
    (fun j => kernel θ (e j) (K j)) (u := fun j => ‖K j‖ * (θ^(e j).natAbs)⁻¹)
    h (fun j => by positivity) (fun j => kernel_bound hθ _ _) x q
  exact (ContinuousLinearMap.apply ℝ (Col) z).hasSum hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary
end
