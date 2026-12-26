module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Box

/-! The enclosing frame has magnetic mass comparable to the square of the leg unit. The planar fourth order deficit of a rescaled leg therefore vanishes along long records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open Projection (shortage)
open Prediction (observedSites mem_observedSites)
open Relative (points)
open Relative.Probe (frame lifted_points)
open Long.Margin (bulk bulk_pos tiny_on)
open Long.Profile (Selected Quiet)
open Critical (slidingConstant slidingConstant_pos)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η M : ℝ} {n L j : ℕ} {a : Point 2 → ℝ}
  {F : Critical.Spacing → SpinConfiguration 2 → Field 2}

theorem bulk_le (hν : IsFreeBoundaryState betaChi ν) (hη : 0 ≤ η) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 3 ≤ n → Selected ν η n → bulk ν (n+j) ≤ C * legUnit ν n^2 := by
  obtain ⟨c,hc,h⟩ := axial_lower hν
  have hS := slidingConstant_pos
  refine ⟨(8:ℝ)^j * (slidingConstant * 4^j) / c,by positivity,fun n hn hs => ?_⟩
  have h₁ := h n hn (hs.weak hη)
  have h₂ := boxSum_scale hν (m := 2^n) (n := 2^(n+j)) (by positivity) (pow_le_pow_right₀ (by decide) (Nat.le_add_right n j))
  rw [div_le_iff₀ (by positivity)] at h₂
  have hz : slidingConstant * (boxSum ν (2^n)/((2^n:ℕ):ℝ)^2) * ((2^(n+j):ℕ):ℝ)^2 =
      slidingConstant*4^j*boxSum ν (2^n) := by
    push_cast
    rw [pow_add,mul_pow,← pow_mul (2:ℝ) j 2,mul_comm j 2,pow_mul (2:ℝ) 2 j]
    norm_num
    field_simp
  rw [hz] at h₂
  have h₃ : boxSum ν (2^n) ≤ axial ν (2^n) * (2:ℝ)^(3*n) / c := by
    rw [le_div_iff₀ hc]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at h₁
    linarith only [h₁]
  rw [bulk,legUnit_sq hν]
  have h₄ : ((2^(n+j):ℕ):ℝ)^3 = 8^j*((2:ℝ)^n)^3 := by
    push_cast
    rw [pow_add,mul_pow,← pow_mul (2:ℝ) j 3,mul_comm j 3,pow_mul (2:ℝ) 3 j]
    norm_num
    ring
  rw [h₄]
  calc 8^j*((2:ℝ)^n)^3*boxSum ν (2^(n+j))
      ≤ 8^j*((2:ℝ)^n)^3*(slidingConstant*4^j*(axial ν (2^n) * (2:ℝ)^(3*n) / c)) := by gcongr; exact h₂.trans (by gcongr)
    _ = 8^j*(slidingConstant*4^j)/c*(((2:ℝ)^n)^6*axial ν (2^n)) := by
      rw [show (2:ℝ)^(3*n) = ((2:ℝ)^n)^3 by rw [← pow_mul,mul_comm]]
      ring

/-- The weighted fourth order deficit of a leg is arbitrarily small. -/
theorem leg_shortage_on {P : ℕ → Prop} (hν : IsFreeBoundaryState betaChi ν)
    (hq : Quiet ν P) (hp : ∀ i, P i → Selected ν η i) (hη : 0 ≤ η) (ha : Bump a M L) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, P n → ∀ᶠ Λ in atTop,
      shortage (freeGraph betaChi_pos.le Λ) (inside Λ (leg ν n a)) 1 ≤ ε := by
  obtain ⟨j,hj⟩ : ∃ j : ℕ, L ≤ 2^j := ⟨L,Nat.lt_two_pow_self.le⟩
  obtain ⟨C,hC,hc⟩ := bulk_le hν hη j
  have hM := ha.scale_nonneg
  let δ := ε/(M^4*C^2+1)
  have hd : 0 < δ := by positivity
  filter_upwards [tiny_on hν hq j hd,eventually_ge_atTop 3] with n hn h3 hs
  filter_upwards [hn hs 0,eventually_ge_atTop (frame 0 (n+j))] with Λ hΛ hf
  have hb := hΛ (observedSites Λ (frame 0 (n+j))) (lifted_points hf)
  have hu := legUnit_pos hν n
  have h₁ := shortage_window (freeGraph betaChi_pos.le Λ) (w := inside Λ (leg ν n a)) (c := M/legUnit ν n)
    (u := flat (observedSites Λ (frame 0 (n+j)))) (fun x => leg_nonneg hν ha x.val) (below_flat ha hj hu)
  have h₂ := pow_le_pow_left₀ (bulk_pos hν _).le (hc n h3 (hp n hs)) 2
  calc _ ≤ (M/legUnit ν n)^4*(δ*(C*legUnit ν n^2)^2) := h₁.trans
        (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left h₂ hd.le)) (by positivity))
    _ = M^4*C^2*δ := by field_simp
    _ ≤ ε := by
      unfold δ
      rw [mul_div_assoc',div_le_iff₀ (by positivity)]
      linarith only [he]

theorem leg_shortage (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hη : 0 ≤ η) (ha : Bump a M L) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, Selected ν η n → ∀ᶠ Λ in atTop,
      shortage (freeGraph betaChi_pos.le Λ) (inside Λ (leg ν n a)) 1 ≤ ε :=
  leg_shortage_on hν (Quiet.of_vanishing hν hF hW (Selected ν η)) (fun _ hs => hs) hη ha he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
