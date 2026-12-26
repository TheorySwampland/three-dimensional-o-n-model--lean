module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mask.Weight
public import ONModel3D.StatisticalMechanics.Susceptibility.Layer.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Fold.Bound

/-! The signed partition pays for all plates simultaneously. The logarithmic loss suffices for stiffness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mask

open Finset Filter MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField
open NonGaussian (twoPoint betaChi)
open NonGaussian.Bridge (freeResponse)
open NonGaussian.Bridge.Prediction (Side)
open Planar.Scaling.Endpoint (layer mirror)
open Planar.IntegerCharge.Growth.Stop (sink)
open Directional (adjacent)
open Moment (X)

variable {R : ℕ} {e : Side} {x y : Site}

open NonGaussian.Threshold (betaChi_pos free_at_chi)
open NonGaussian.Bridge (response_le_twoPoint)
open Bond (test)
variable {S U : Finset Site} {p : Site → ℝ} {c : ℝ}

/-- Pay for every retained point in the same partition. The mixed term only
measures the interaction of the source with the two endpoints. -/
theorem partition (R : ℕ) (hc : 0 ≤ c) (hp : 0 ≤ p) {B : ℝ}
    (h : ∀ D : Finset Site, pair D 0 (sink R) ≤ B + c^2 * retained R p D) :
    G (sink R) ≤ B + 2*c * ∑ x ∈ box (2*R), p x * (G x + G (x-sink R)) := by
  have hK : test (support R) (ends R - source R c p) kernel ≤
      test (support R) (ends R) kernel + test (support R) (source R c p) kernel -
        G (sink R) + B := by
    refine Bond.dominate betaChi_pos.le (ends_nonneg R) (source_nonneg R hc hp) ?_
    intro D E hd
    have h₁ := ends_loss R D
    have h₂ := paid R hc hp hd
    have h₃ := h D
    unfold loss at h₁ h₂
    change test _ _ (pair D) + test _ _ (pair E) ≤ _
    linarith only [h₁,h₂,h₃]
  rw [test_signed, mixed_eq] at hK
  linarith only [hK]

theorem envelope : Envelope := by
  obtain ⟨A,hA,ha⟩ := Layer.cost_le
  obtain ⟨B,hB,hb⟩ := Fold.bound
  let L := Real.sqrt (B*A)
  have hL : 0 < L := Real.sqrt_pos.mpr (mul_pos hB hA)
  have hs : L^2 = B*A := Real.sq_sqrt (mul_pos hB hA).le
  refine ⟨B*A + 2*L*A,by positivity,?_⟩
  filter_upwards [ha,hb,eventually_ge_atTop 1] with R ha' hb' hR
  obtain ⟨p,hp,he,hf⟩ := ha'
  have hx : 0 < X R := NonGaussian.Threshold.boxSum_pos free_at_chi R
  have hr : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have hm : 0 ≤ amplitude R := by unfold amplitude; positivity
  have hd : 0 ≤ density R := by unfold density; positivity

  have ht := partition R (mul_nonneg hL.le hm) hp
    (B := B*A * (density R ^ 2 * X R)) (by
      intro D
      refine (hb' D).trans ((mul_le_mul_of_nonneg_left (hf D) hB.le).trans_eq ?_)
      rw [mul_pow L,hs]
      ring)
  refine (ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity)))).trans ?_
  have h0 := Real.log_nonneg hr
  have h1 : 0 ≤ B*A*(density R * amplitude R * (1+Real.log R)) := by positivity
  have h2 : 0 ≤ 2*L*A*(density R^2 * X R) := by positivity
  linarith only [h1,h2]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mask
end
