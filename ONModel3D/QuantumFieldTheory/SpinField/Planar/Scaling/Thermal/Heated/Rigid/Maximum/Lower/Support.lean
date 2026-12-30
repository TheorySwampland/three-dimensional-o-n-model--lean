module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Lower.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Table

/-! Once the inner radius is fixed sufficiently large, every inner pair has a full thermal spacing. -/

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

open QFTInfra.Foundation (Point)
open Heat.Kernel (mesh index)
open Infrared.Correlation (interior geometry)
open Infrared.Correlation renaming outer → exterior

variable {u : ℕ → ℕ} {s : ℝ} {v w : Point 2}

open Infrared (Cubic)
open Heat.Kernel (region)

def Separated (r : ℝ) :=
  ∀ (γ : Cubic) (P : Heat.Shape), P ∈ region (interior.rotate γ) exterior →
    1 < r * ‖P.1.1 - P.1.2‖

theorem separated : ∀ᶠ r : ℝ in atTop, Separated r := by
  have h : Heat.Separated interior := ⟨geometry.inner.1.1,geometry.inner.2.1,geometry.apart_inner⟩
  have ht : Tendsto (fun r : ℝ => r/2) atTop atTop := tendsto_id.atTop_div_const two_pos
  filter_upwards [ht.eventually h.inner_dist,eventually_gt_atTop 0] with r hr hp γ P hP
  have hl := hr γ _ hP.1.1 _ hP.1.2
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r/2)] at hl
  linarith only [hl]

private theorem inner_leg (h : StrictMono u) (hu : ∀ i, 0 < u i) (r : Spacing)
    (hk : r.val < k) (hv : ‖v‖ ≤ 1/16) :
    ∀ᶠ i in atTop, site (hu i) r v ∈ box (k*u i) := by
  have hl := (mul_le_of_le_one_right r.property.le (hv.trans (by norm_num))).trans_lt hk
  filter_upwards [(location h hu r v).eventually_le_const hl] with i hi
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr (hu i))] at hi
  rw [mem_box_norm,Nat.cast_mul,mul_comm (k:ℝ)]
  exact hi

theorem inner_location (h : StrictMono u) (hu : ∀ i, 0 < u i) (r : Spacing)
    (hs : Separated r.val) (hk : r.val < k) {γ : Cubic} {P : Heat.Shape}
    (hP : P ∈ region (interior.rotate γ) exterior) :
    ∀ᶠ i in atTop, site (hu i) r P.1.1 ∈ box (k*u i) ∧
      site (hu i) r P.1.2 ∈ box (k*u i) ∧
      (u i:ℝ) ≤ ‖site (hu i) r P.1.1 - site (hu i) r P.1.2‖ := by
  have hin := geometry.inside.rotate γ
  have h₁ := Heat.Kernel.inner_norm _ (fun x hx => (hin x hx).1) hP.1.1
  have h₂ := Heat.Kernel.inner_norm _ (fun x hx => (hin x hx).2) hP.1.2
  filter_upwards [inner_leg h hu r hk h₁,inner_leg h hu r hk h₂,
    (difference h hu r P.1.1 P.1.2).eventually_const_le (hs _ _ hP)] with i hi hj hg
  rw [le_inv_mul_iff₀ (Nat.cast_pos.mpr (hu i)),mul_one] at hg
  exact ⟨hi,hj,hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum
end
