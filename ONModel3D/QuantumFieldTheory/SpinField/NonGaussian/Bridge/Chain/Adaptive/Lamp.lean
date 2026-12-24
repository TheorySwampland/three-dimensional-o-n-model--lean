module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.VolumeMean
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Response
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Site

/-! The marks of a distant end at an intact site. The same-sign triangle, summed over the ring around
the site, compares the mark with one far leg with the leg of the distant end and with its time at the
site before the ends in the panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Bridge Bridge.Arm Relative.Weak Relative
open StatisticalMechanics.PhaseDiagram
open Bridge.Prediction (region)
open Critical (slidingConstant slidingConstant_pos)
open Charge.Tail (radius radius_sub)
open NearLeg (width width_pos)
open Qualification (amplitude amplitude_pos)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial axial_pos boxDensity boxDensity_pos betaChi_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ℝ}

theorem lamp (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) : ∃ C : ℝ, 0 < C ∧
    ∀ {Λ : Finset Site} (h0 : (0:Site) ∈ Λ) {q : ↥Λ → ℝ} {A : Finset ↥Λ} {t x : ↥Λ} {i : ℕ} {v : Site},
      0 ≤ q → q ≤ 1 → Pristine ν q A → x ∈ A → ring Λ i x ⊆ A → region x.val (2*2^i) ⊆ Λ → v ∈ Λ →
      (2:ℝ)^i ≤ ‖v - x.val‖ →
      Real.sqrt (q t) * (state q h0).visit x.val t.val v ≤ 2 / (((2:ℝ)^i)^3 * axial ν (12*2^i)) *
        (axial ν (2^i) * ∑ z ∈ A, pairResponse (freeGraph betaChi_pos.le Λ) q t z x +
          C * width ν ρ i * ((2:ℝ)^i)^3 * boxDensity ν (2^i) *
            response (freeGraph betaChi_pos.le Λ) q t x) := by
  obtain ⟨C,hC,hrow⟩ := local_row_far hν hρ hρ'
  have hs := slidingConstant_pos
  refine ⟨C*slidingConstant,by positivity,?_⟩
  intro Λ h0 q A t x i v hq hq1 hpr hx hring hreg hv hfar
  classical
  set G := freeGraph betaChi_pos.le Λ
  set J := state q h0
  have hU := axial_pos hν (12*2^i)
  have hw := (width_pos hν ρ i).le
  have hq0 := Real.sqrt_nonneg (q t)
  have hone (z : ↥Λ) (hz : z ∈ A) : Real.sqrt (q z) = 1 := by rw [hpr.clean z hz,Real.sqrt_one]
  set Q : Finset Site := (ring Λ i x).image Subtype.val
  have hQ (F : Site → ℝ) : ∑ z ∈ Q, F z = ∑ z ∈ ring Λ i x, F z.val :=
    Finset.sum_image fun _ _ _ _ h => Subtype.ext h
  have h₁ : J.pair x.val v ≤ axial ν (2^i) := pair_far hν hq1 h0 x.property hv (by
    rw [norm_sub_rev]; push_cast; exact hfar)
  have h₂ : ∑ z ∈ Q, J.visit x.val v z ≤ C*slidingConstant * width ν ρ i * ((2:ℝ)^i)^3 * boxDensity ν (2^i) := by
    calc ∑ z ∈ Q, J.visit x.val v z ≤ ∑ z ∈ Q, Bridge.fourPoint ν x.val x.val v z := by
          refine Finset.sum_le_sum fun z hz => ?_
          obtain ⟨y,-,rfl⟩ := Finset.mem_image.mp hz
          exact visit_full hν hq1 h0 x.property hv y.property
      _ ≤ ∑ z ∈ (box (2*2^i)).image (x.val + ·), Bridge.fourPoint ν x.val x.val v z := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => fourPoint_sign hν _ _ _
          obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
          refine Finset.mem_image.mpr ⟨y.val - x.val,Critical.mem_box_norm.mpr ?_,by abel⟩
          exact (mem_ring.mp hy).2.trans_eq (by push_cast; ring)
      _ ≤ C * width ν ρ i * ((2:ℝ)^i)^3 * boxDensity ν (radius (v-x.val)) := hrow i x.val v hfar
      _ ≤ C * width ν ρ i * ((2:ℝ)^i)^3 * (slidingConstant * boxDensity ν (2^i)) := by
          refine mul_le_mul_of_nonneg_left (density_far hν (by positivity) ?_) (by positivity)
          have : (((2^i:ℕ)):ℝ) ≤ (radius (v-x.val):ℝ) := by
            rw [radius_sub,dist_eq_norm]; push_cast; exact hfar
          exact_mod_cast this
      _ = _ := by ring
  have hn := near_visit J x.val t.val v Q h₁ h₂
  have hm := ring_mass hν hpr hx hring hreg
  have e₁ : ∑ z ∈ Q, J.pair x.val z = around G (ring Λ i) q x := by
    rw [hQ,around]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [response_state h0,hone x hx,hone z (hring hz),one_mul,one_mul]
  have e₂ : Real.sqrt (q t) * ∑ z ∈ Q, J.visit x.val t.val z ≤ ∑ z ∈ A, pairResponse G q t z x := by
    rw [hQ,Finset.mul_sum]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z hz => ?_)) (Finset.sum_le_sum_of_subset_of_nonneg
      hring fun z _ _ => pairResponse_nonneg _ hq _ _ _)
    rw [pairResponse_state h0,hone z (hring hz),hpr.clean x hx,mul_one,mul_one]
  have e₃ : Real.sqrt (q t) * J.pair x.val t.val = response G q t x := by
    rw [response_state h0,hone x hx,mul_one,J.pair_comm]
  have hvis : 0 ≤ J.visit x.val t.val v := J.nonneg _
  rw [e₁] at hn
  have hP : 0 < ((2:ℝ)^i)^3 * axial ν (12*2^i) / 2 := by positivity
  have h₃ : (((2:ℝ)^i)^3 * axial ν (12*2^i) / 2) * (Real.sqrt (q t) * J.visit x.val t.val v) ≤
      axial ν (2^i) * ∑ z ∈ A, pairResponse G q t z x +
        C*slidingConstant * width ν ρ i * ((2:ℝ)^i)^3 * boxDensity ν (2^i) * response G q t x := by
    calc _ ≤ around G (ring Λ i) q x * (Real.sqrt (q t) * J.visit x.val t.val v) :=
          mul_le_mul_of_nonneg_right hm (mul_nonneg hq0 hvis)
      _ = Real.sqrt (q t) * (around G (ring Λ i) q x * J.visit x.val t.val v) := by ring
      _ ≤ Real.sqrt (q t) * (axial ν (2^i) * ∑ z ∈ Q, J.visit x.val t.val z +
          C*slidingConstant * width ν ρ i * ((2:ℝ)^i)^3 * boxDensity ν (2^i) * J.pair x.val t.val) :=
          mul_le_mul_of_nonneg_left hn hq0
      _ = axial ν (2^i) * (Real.sqrt (q t) * ∑ z ∈ Q, J.visit x.val t.val z) +
          C*slidingConstant * width ν ρ i * ((2:ℝ)^i)^3 * boxDensity ν (2^i) *
            (Real.sqrt (q t) * J.pair x.val t.val) := by ring
      _ ≤ _ := by
        rw [e₃]
        exact add_le_add (mul_le_mul_of_nonneg_left e₂ (axial_pos hν _).le) le_rfl
  rw [show 2 / (((2:ℝ)^i)^3 * axial ν (12*2^i)) = (((2:ℝ)^i)^3 * axial ν (12*2^i) / 2)⁻¹ by
    rw [inv_div],inv_mul_eq_div,le_div_iff₀ hP,mul_comm]
  exact h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
