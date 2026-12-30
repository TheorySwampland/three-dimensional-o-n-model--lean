module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Wall.Visit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The prediction estimates throughout the interval of reported cell widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Wall

open Filter MeasureTheory
open Critical NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Selection.Network Selection.Network.Height
open Selection.Network.Eliminate (sampleMesh)
open Selection.Network.Eliminate.Origin (Middle)
open Selection.Letter.Packet.Field.Radial (System)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

def Scales (ν : ProbabilityMeasure Ω) (ℓ n : ℕ) (b d K : ℝ) : Prop :=
  ∀ r t : ℕ, 1 ≤ r → r ≤ t → t ≤ n →
    Split ν (width ℓ*r) (width ℓ*t) (d^(-(1/40:ℝ))) (K*((r:ℝ)/t)^b)

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {R : Spacing} {Δ C D q : ℝ}

/-- All length ratios in cells are unchanged on the underlying
lattice. Only the minimum radius and the visit need to be checked. -/
theorem scales (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ)
    (hR : R.val < 1/4096) (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : 3 < q)
    (hm : Middle ν S p Q R C) (hh : Hidden hν S p Q R (2/R.val) q D) :
    ∃ b : ℝ, 3 < b ∧ b < 4 ∧ ∃ K > (0:ℝ), ∃ U ∈ 𝓝 Q, ∃ r₀ : ℕ, ∃ ε > (0:ℝ),
      ∀ d : ℝ, 0 < d → d ≤ ε → ∀ ℓ n : ℕ, r₀ ≤ width ℓ → (n:ℝ) ≤ d⁻¹ →
      (∀ i, width ℓ ≤ i → i ≤ width ℓ*n → law ν S (probeUnit ν S p) (sampleMesh R i) ∈ U) →
      Scales ν ℓ n b d K := by
  obtain ⟨b,hb,hb',K,hK,U,hU,hv⟩ := visit hν ht hS hp hQ s hR hC hD hq hm hh
  obtain ⟨r₀,h₀⟩ := eventually_atTop.mp hv
  obtain ⟨ε,hε,_,he⟩ := absorb_log K 1 (by norm_num : (0:ℝ) < 1/40)
  refine ⟨b,hb,hb',K,hK,U,hU,r₀,ε,hε,?_⟩
  intro d hd hd' ℓ n hw hn hl r t hr hrt htn
  have hw₀ : (width ℓ:ℝ) ≠ 0 := (Nat.cast_pos.mpr (width_pos _)).ne'
  have hw₁ : width ℓ ≤ width ℓ*r := Nat.le_mul_of_pos_right _ hr
  have h₁ := h₀ _ (hw.trans hw₁) _ (Nat.mul_le_mul_left _ hrt) fun i hi hi' =>
    hl i (hw₁.trans hi) (hi'.trans (Nat.mul_le_mul_left _ htn))
  rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ hw₀,mul_div_mul_left _ _ hw₀] at h₁
  refine h₁.mono ?_ le_rfl
  have h₂ : (t:ℝ)/r ≤ d⁻¹ :=
    (div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.mpr hr)).trans ((Nat.cast_le.mpr htn).trans hn)
  have hr₀ : 0 < r := hr
  have ht₀ : 0 < t := hr.trans hrt
  have h₃ := Real.log_le_log (by positivity) h₂
  rw [Real.log_inv] at h₃
  refine (mul_le_mul_of_nonneg_left
    (show Real.log ((t:ℝ)/r) ≤ 1-Real.log d by linarith only [h₃]) hK.le).trans ?_
  rw [Real.rpow_neg hd.le,← one_div,le_div_iff₀ (by positivity)]
  simpa only [pow_one] using he d hd hd'

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
