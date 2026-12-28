module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare.Rough
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Drop.Result
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Axis

/-! The shorter axial value in the six-point bound can be
removed by strong induction. A rough sixth power is enough here
because the next step compares only fixed multiples of a record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare

open StatisticalMechanics.PhaseDiagram NonGaussian NonGaussian.NearLeg
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open Bridge
open Scaling.Collision (State)

open Long.Range (dyadicWeight_scale)
open Ratio.Mark (width_same)

def power (n i : ℕ) := ((2:ℝ)^n / 2^i)^6

theorem power_pos (n i : ℕ) : 0 < power n i := by unfold power; positivity

private theorem transform {x y z b B w c C F R : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hb : 0 < b) (hw : 0 ≤ w) (hc : 0 < c) (hF : 0 < F)
    (hl : c*b ≤ B) (hu : w ≤ R^3 * (C*b))
    (he : B^2 * x^2 ≤ F * w^2 * y * z) :
    x^2 ≤ F * (C/c)^2 * R^6 * y * z := by
  have h₁ := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos hc hb).le hl 2)
    (sq_nonneg x)).trans he
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hu 2) hF.le) hy) hz)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (mul_pos hc hb))
  exact h₂.trans_eq (by field_simp)

theorem square {ρ C : ℝ} (hp : 0 ≤ ρ) (hp' : ρ < 3) (hC : 1 ≤ C) :
    ∃ D > (0:ℝ), ∀ (β : Band) {i n : ℕ}, 6 ≤ i → i ≤ n →
      let ν := XY.freeState (β : ℝ)
      Charge.Regular (amplitude ν) (-ρ) C (2^n) →
      axial ν (2^i)^2 ≤ D * power n i * axial ν (2^n) * axial ν (2^(i-4)) := by
  obtain ⟨F,hF,he⟩ := rough hp hp'
  obtain ⟨c,hc,hl⟩ := Return.Patch.amplitude_multiple ρ hC 128

  have hC' := zero_lt_one.trans_le hC
  refine ⟨F * (C/c)^2, by positivity,?_⟩
  intro β i n hi hin ν h
  have hν : Active ν := Active.band β
  have hn := hν.axial_nonneg (2^n)
  have hb := hν.amplitude_pos (2^n)
  have hw := Ratio.Window.width_pos hν ρ i
  have hr : 1 ≤ (2:ℝ)^n / 2^i := (one_le_div (by positivity)).mpr
    (pow_le_pow_right₀ one_le_two hin)
  have ht := Real.rpow_le_rpow_of_exponent_le hr hp'.le
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at ht
  refine transform hn (hν.axial_nonneg _) hb hw.le hc hF
    (hl hν n (by omega) h) ?_ (he β hi hin)
  have hu : width ν ρ n ≤ C * amplitude ν (2^n) := width_same h
  exact (dyadicWeight_scale (amplitude ν) ρ hin).trans
    (mul_le_mul ht hu (Ratio.Window.width_pos hν _ _).le (by positivity))

private theorem induction_bound {x y z D A : ℝ} {n i : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 < D) (ha : D * 16^6 ≤ A)
    (hi : 4 ≤ i)
    (hz : z ≤ A * power n (i-4) * y)
    (he : x^2 ≤ D * power n i * y * z) :
    x ≤ A * power n i * y := by
  have hp := power_pos n i
  have hA := lt_of_lt_of_le (by positivity) ha
  have ht : power n (i-4) = power n i * 16^6 := by
    unfold power
    rw [← mul_pow]
    congr 1
    rw [show (16:ℝ) = 2^4 by norm_num]
    have h : (2:ℝ)^i = 2^(i-4) * 2^4 := by rw [← pow_add,Nat.sub_add_cancel hi]
    rw [h]
    field_simp

  rw [ht] at hz
  apply (sq_le_sq₀ hx (by positivity)).mp
  refine (he.trans (mul_le_mul_of_nonneg_left hz (by positivity))).trans ?_
  have h' := mul_le_mul_of_nonneg_right ha
    (by positivity : 0 ≤ A * (power n i)^2 * y^2)
  linarith only [h']

theorem envelope {ρ C : ℝ} (hp : 0 ≤ ρ) (hp' : ρ < 3) (hC : 1 ≤ C) :
    ∃ A > (0:ℝ), ∀ (β : Band) {n : ℕ},
      let ν := XY.freeState (β : ℝ)
      Charge.Regular (amplitude ν) (-ρ) C (2^n) →
      ∀ i : ℕ, 6 ≤ i → i ≤ n → axial ν (2^i) ≤ A * power n i * axial ν (2^n) := by
  obtain ⟨D,hD,h⟩ := square hp hp' hC
  let e := axial (XY.freeState (betaChi/2)) (2^10)
  have he : 0 < e := free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) _
  let A := max (D * 16^6) (D / e)
  have hA : 0 < A := (div_pos hD he).trans_le (le_max_right ..)
  refine ⟨A,hA,?_⟩
  intro β n ν hr i
  have hν : Active ν := Active.band β
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi hin
    have hu := h β hi hin hr
    have h₀ := hν.axial_pos (2^i)
    have h₁ := hν.axial_pos (2^n)
    rcases le_total 10 i with hj|hj
    · exact induction_bound h₀.le h₁.le hD (le_max_left ..) (by omega)
        (ih (i-4) (by omega) (by omega) (by omega)) hu

    have hx : e ≤ axial ν (2^i) :=
      (StatisticalMechanics.PhaseDiagram.Threshold.free_twoPoint_mono (half_pos NonGaussian.Threshold.betaChi_pos).le β.property.1 _).trans
        (hν.regular.axial_antitone (Nat.pow_le_pow_right (by decide) hj))
    have hz : axial ν (2^(i-4)) ≤ 1 :=
      (le_abs_self _).trans (abs_spinTwoPoint_le_one ν _)
    have ha : D * axial ν (2^(i-4)) ≤ A * axial ν (2^i) :=
      (mul_le_of_le_one_right hD.le hz).trans (((div_le_iff₀ he).mp
        (show D/e ≤ A from le_max_right ..)).trans (mul_le_mul_of_nonneg_left hx hA.le))
    have hₚ := power_pos n i
    apply le_of_mul_le_mul_right _ h₀
    linarith only [hu, mul_le_mul_of_nonneg_right ha (mul_nonneg hₚ.le h₁.le)]

variable {ρ C : ℝ}

theorem shift (hp : 0 ≤ ρ) (hp' : ρ < 3) (hC : 1 ≤ C) (d : ℕ) :
    ∃ K > (0:ℝ), ∀ (β : Band) (j : ℕ), d + 6 ≤ j →
      let ν := XY.freeState (β : ℝ)
      Charge.Regular (amplitude ν) (-ρ) C (2^j) →
      axial ν (2^(j-d)) ≤ K * axial ν (2^j) := by
  obtain ⟨D,hD,he⟩ := envelope hp hp' hC
  refine ⟨D * ((2:ℝ)^d)^6, by positivity,?_⟩
  intro β j hj ν hr
  have ht : power j (j-d) = ((2:ℝ)^d)^6 := by
    unfold power
    rw [show (2:ℝ)^j = 2^d * 2^(j-d) by rw [← pow_add, Nat.add_sub_of_le (by omega : d ≤ j)],
      mul_div_cancel_right₀ _ (by positivity)]
  rw [← ht]
  exact he β hr (j-d) (by omega) (by omega)

theorem outside (hp : 0 ≤ ρ) (hp' : ρ < 3) (hC : 1 ≤ C) (L : ℕ) :
    ∃ K > (0:ℝ), ∀ (β : Band) (j : ℕ), 7 ≤ j →
      let ν := XY.freeState (β : ℝ)
      Charge.Regular (amplitude ν) (-ρ) C (2^j) →
      ∀ y ∈ box (L*2^j), axial ν (2^j) ≤ K * twoPoint ν y := by
  obtain ⟨D,hD,he⟩ := shift hp hp' hC 1
  let m := 3*L*2
  refine ⟨D^m, pow_pos hD _, ?_⟩
  intro β j hj ν hr y hy
  have hν : Active ν := Active.band β
  have hr' := he β j hj hr

  have hg : 2^(j-1) + 2^(j-1) = (2:ℕ)^j := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j)]
  have hm : axial ν (m*2^(j-1)) ≤ twoPoint ν y := by
    apply hν.magnetic_order.axis_le
    refine (Charge.Cube.l1_le hy).trans_eq ?_
    rw [show m = 3*L*2 from rfl, Nat.mul_assoc, Nat.mul_assoc, ← pow_succ',
      Nat.sub_add_cancel (by omega : 1 ≤ j)]
  have hh := Decay.Growth.convex_extend hν.axial_pos hν.regular.axial_logConvex
    (2^(j-1)) (2^(j-1)) m
  rw [hg] at hh
  have hn : axial ν (2^j+m*2^(j-1)) ≤ twoPoint ν y :=
    (hν.magnetic_order.antitone (Nat.le_add_left _ _)).trans hm
  have ht := hh.trans (mul_le_mul (pow_le_pow_left₀
    (hν.axial_nonneg _) hr' m) hn (hν.axial_nonneg _) (by
      have := hν.axial_pos (2^j)
      change 0 ≤ (D * axial ν (2^j)) ^ m
      positivity))
  apply le_of_mul_le_mul_left _ (pow_pos (hν.axial_pos (2^j)) m)
  rw [pow_succ, mul_pow] at ht
  change _ ≤ D^m * axial ν (2^j)^m * twoPoint ν y at ht
  exact ht.trans_eq (by ring)

open Filter

theorem gain {L : ℝ} (hL : 0 < L) :
    ∃ d : ℕ, 8 ≤ d ∧ ∀ {ν : State}, Active ν → ∀ j ≥ d, ∀ y ∈ box (6*2^(j-d)),
      L * axial ν (2^j) ≤ twoPoint ν y := by
  obtain ⟨m,hm⟩ := exists_nat_gt (L * 4000000)
  have hm' : 0 < m := Nat.cast_pos (α := ℝ) |>.mp ((by positivity : 0 < L*4000000).trans hm)
  obtain ⟨d,hd,hb⟩ := ((eventually_ge_atTop (8:ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually_ge_atTop
      (256*18*m^7))).exists
  refine ⟨d,hd,?_⟩
  intro ν hν j hj y hy
  let r := 18*2^(j-d)
  have hr : 0 < r := by unfold r; positivity
  have hu : 256*r*m^7 ≤ 2^j := by
    calc 256*r*m^7 = 256*18*m^7 * 2^(j-d) := by unfold r; ring
      _ ≤ 2^d * 2^(j-d) := Nat.mul_le_mul_right _ hb
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le hj]
  have hv : axial ν r ≤ twoPoint ν y :=
    hν.magnetic_order.axis_le ((Charge.Cube.l1_le hy).trans_eq (by unfold r; ring))
  have he : axial ν (2^j) ≤ 4000000 / m * axial ν r :=
    (hν.magnetic_order.antitone hu).trans (Critical.Drop.axial_power_gain hν.regular hr hm')
  have hh : L * (4000000 / (m:ℝ)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one (Nat.cast_pos.mpr hm')]
    exact hm.le
  exact (mul_le_mul_of_nonneg_left he hL.le).trans
    ((mul_assoc ..).symm.le.trans ((mul_le_of_le_one_left (hν.axial_nonneg _) hh).trans hv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare
end
