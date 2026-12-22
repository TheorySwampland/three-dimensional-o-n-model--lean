module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.Row

/-! The induction uses only the original magnetic box density at
the distance of the farther ordinary end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open MeasureTheory Bridge Threshold
open Charge.Tail (radius radius_sub)
open Critical (slidingConstant slidingConstant_pos pointDecayConstant pointDecayConstant_pos)

/-- A simultaneous bound with prescribed minimum distance. -/
def Control (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (i : ℕ) (Z : ℝ) : Prop :=
  ∀ u v : Site, (2:ℝ)^i ≤ ‖u‖ → (2:ℝ)^i ≤ ‖v‖ →
    fourPoint ν 0 0 u v ≤ Z * boxDensity ν (radius v) * width ν ρ i

def Outer (D : ℕ) (b : Site) : Prop := (D:ℝ) ≤ 4 * ‖b‖ ∧ ‖b‖ ≤ 2*D

def Inner (i : ℕ) (x : Site) : Prop := (2:ℝ)^i ≤ 8 * ‖x‖ ∧ ‖x‖ ≤ (2:ℝ)^i / 4

theorem cast_radius (b : Site) : (radius b:ℝ) = ‖b‖ := by
  simpa only [sub_zero,dist_zero_right] using radius_sub b 0

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {i D R : ℕ}
    {b z : Site} {ρ Z : ℝ}

theorem box_multiple (hν : IsFreeBoundaryState betaChi ν) (hD : 0 < D) {c : ℕ} (hc : 0 < c) :
    boxSum ν (c*D) ≤ slidingConstant * c^2 * boxSum ν D := by
  have h := boxSum_scale hν hD (Nat.le_mul_of_pos_left _ hc)
  rw [div_le_iff₀ (by positivity),Nat.cast_mul] at h
  exact h.trans_eq (by field_simp)

def factor : ℝ := (pointDecayConstant + slidingConstant * 3^2) * 8^3

theorem factor_pos : 0 < factor := by
  have hp := pointDecayConstant_pos
  have hs := slidingConstant_pos
  unfold factor
  positivity

theorem density_near (hν : IsFreeBoundaryState betaChi ν) (hD : 0 < D)
    (hl : (D:ℝ) ≤ 8*‖b‖) (hu : ‖b‖ ≤ 3*D) :
    boxDensity ν (radius b) ≤ factor * boxDensity ν D := by
  rw [← cast_radius] at hl hu
  have hR : 0 < (radius b:ℝ) := by
    have : (0:ℝ) < D := by positivity
    linarith
  have hs : radius b ≤ 3*D := by exact_mod_cast hu
  have ht := (boxSum_mono hν hs).trans (box_multiple hν hD (by decide : 0 < 3))
  rw [Nat.cast_ofNat] at ht
  have hx := boxSum_pos hν D
  have hp := pointDecayConstant_pos
  have hc := slidingConstant_pos
  rw [boxDensity,boxDensity,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (slidingConstant * 3^2 * boxSum ν D) * (8 * (radius b:ℝ))^3 := by gcongr
    _ ≤ _ := by
      unfold factor
      linarith only [mul_nonneg (mul_nonneg hp.le hx.le) (pow_nonneg hR.le 3)]

theorem point_near (hν : IsFreeBoundaryState betaChi ν) (hD : 0 < D)
    (hl : (D:ℝ) ≤ 8*‖z‖) : twoPoint ν z ≤ factor * boxDensity ν D := by
  have h := twoPoint_le_density hν hD (by decide : 0 < 8) (x := z) (by simpa using hl)
  rw [Nat.cast_ofNat] at h
  have ht := slidingConstant_pos
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (boxDensity_pos hν hD).le)
  unfold factor
  linarith

theorem Outer.distance (hb : Outer D b) (hd : 64 * (2:ℝ)^i ≤ D) (hz : ‖z‖ ≤ (2:ℝ)^i) :
    (D:ℝ) ≤ 8 * ‖b-z‖ ∧ ‖b-z‖ ≤ 3 * D := by
  constructor
  · linarith only [hd,hb.1,hz,norm_le_norm_sub_add b z,norm_nonneg z]
  · linarith only [hd,hb.2,hz,norm_sub_le b z,norm_nonneg z]

theorem window_input (hν : IsFreeBoundaryState betaChi ν) (hZ : 1 ≤ Z)
    (h : ∀ j < i, Control ν ρ j Z) (hd : 64 * (2:ℝ)^i ≤ D)
    (hb : Outer D b) {S : Finset Site} (hs : ∀ x ∈ S, Inner i x) :
    Input ν ρ i b S (Z * (factor * boxDensity ν D)) := by
  have hp : 0 < (2:ℝ)^i := by positivity
  have hD : 0 < D := Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hd)
  have hf := factor_pos
  have hu := boxDensity_pos hν hD
  have ht : factor * boxDensity ν D ≤ Z * (factor * boxDensity ν D) :=
    le_mul_of_one_le_left (by positivity) hZ
  have hc (x) (hx : x ∈ S) := hb.distance hd (show ‖x‖ ≤ (2:ℝ)^i from by
    linarith only [(hs x hx).2,hp])
  have hj {j : ℕ} (hl : 64*2^j ≤ 2^i) : 64*(2:ℝ)^j ≤ 2^i := by exact_mod_cast hl
  refine ⟨by positivity,?_,(point_near hν hD (by linarith [hb.1])).trans ht,
    fun x hx => (point_near hν hD (hc x hx).1).trans ht,?_,?_,?_,?_⟩
  · intro he
    have := hb.1
    rw [← he,norm_zero] at this
    linarith
  · exact fun x hx => by rw [dist_zero_left]; exact (hs x hx).1
  · intro x hx
    rw [dist_eq_norm]
    linarith only [hd,hp,(hc x hx).1]
  · intro j hl x hx t
    apply le_trans _ ht
    apply point_near hν hD
    have ha := norm_le_norm_sub_add (Mirror.tip (2^j) t x) x
    rw [← dist_eq_norm,Mirror.tip_dist,Nat.cast_pow,Nat.cast_two] at ha
    exact (hb.distance hd (by linarith only [ha,(hs x hx).2,hj hl,hp])).1
  · intro j hl x hx t
    have hji : j < i := (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).lt_iff_lt.mp
      (by linarith only [hj hl,show 0 < (2:ℝ)^j by positivity])
    rw [fourPoint_comm_right,Mirror.center hν]
    have hv : (2:ℝ)^j ≤ ‖Mirror.tip (2^j) t x-x‖ := by
      rw [← dist_eq_norm,Mirror.tip_dist,Nat.cast_pow,Nat.cast_two]
    refine (h j hji _ _ hv (by linarith only [hj hl,(hc x hx).1,hd,hp])).trans ?_
    rw [mul_comm (width _ _ _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (density_near hν hD (hc x hx).1 (hc x hx).2)
        (zero_le_one.trans hZ)) (width_pos hν _ _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg
end
