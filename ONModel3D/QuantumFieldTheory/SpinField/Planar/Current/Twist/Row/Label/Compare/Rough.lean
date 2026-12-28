module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare.Ends
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Step.Far
import Mathlib.Tactic.Abel

/-! Place two short dipoles at opposite ends of a long axial
interval. The six-point exchange gives a squared comparison of
the near and far ordinary readings, with one shorter radius on
the right. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare

open StatisticalMechanics.PhaseDiagram NonGaussian NonGaussian.NearLeg
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open Bridge
open Scaling.Collision (State)

open Dipole (corr mixed)
open Bridge.Arm (labels_cons labels_nil)
open Dipole.Label (Far)
open XY (evaluation)

theorem six {ρ : ℝ} (hρ : 0 ≤ ρ) (hh : ρ < 3) :
    ∃ C > (0:ℝ), ∀ (β : Band) (i : ℕ), 6 ≤ i →
      let ν := XY.freeState (β : ℝ)
      ∀ x y a b : Site, (2:ℝ)^i ≤ dist a b → (2:ℝ)^i ≤ dist y x →
      (2:ℝ)^i ≤ dist a x → (2:ℝ)^i ≤ dist b x →
      (2:ℝ)^i ≤ dist a y → (2:ℝ)^i ≤ dist b y →
      mixed ν y x a b ≤ C * width ν ρ i ^ 2 * axial ν (2^(i-4)) := by
  obtain ⟨C,hC,h⟩ := balanced hρ hh 2 1
  refine ⟨C,hC,?_⟩
  intro β i hi ν x y a b hab hyx hax hbx hay hby
  have hs : ∀ z ∈ ({x,y} : Finset Site), (2:ℝ)^i ≤ dist a z ∧ (2:ℝ)^i ≤ dist b z := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ⟨hax,hbx⟩
    exact ⟨hay,hby⟩
  have hp : ([y,x] : List Site).Pairwise (Far (2^i)) := by
    simpa [List.pairwise_cons,Far] using hyx
  have hm := h β i hi a b {x,y} hab hs (2^i) (show 0 < (2:ℕ)^i by positivity) (by simp) [y] [x]
    rfl rfl (by simp) hp
  rw [labels_cons, labels_cons, labels_nil, mul_one, mul_one, div_pow] at hm
  change mixed ν y x a b ≤ C * budget ν ρ i ^ 2 * ((↑(2^i:ℕ):ℝ)^(-ρ))^2 *
    axial ν (2^(i-4)) at hm
  have hz : 0 < (2:ℝ)^i := by positivity
  have hw : budget ν ρ i * ((2:ℝ)^i)^(-ρ) = width ν ρ i := by
    rw [budget, mul_right_comm, ← Real.rpow_add hz, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [Nat.cast_pow,Nat.cast_two, mul_assoc C, ← mul_pow, hw] at hm
  exact hm

open NonGaussian.Threshold.Step (axis_norm)

private theorem algebra {B b w x a g h C Z D H J : ℝ}
    (ha : 0 ≤ a) (hag : a ≤ g) (hgh : g ≤ h) (hC : 0 ≤ C)
    (hb : b^2 ≤ B) (hw : B ≤ w^2)
    (hd : D ≤ C*w^2*h)
    (hH : 0 ≤ H) (h₁ : H ≤ Z*g*w) (h₂ : J ≤ Z*g*w)
    (he : B*(x^2-a^2) ≤ a*D + H*J) :
    b^2*x^2 ≤ (C+Z^2+1)*w^2*g*h := by
  have hg := ha.trans hag
  have hh := hg.trans hgh
  have hA := pow_le_pow_left₀ ha hag 2
  have hK := mul_le_mul_of_nonneg_left hgh hg
  have hL := mul_le_mul hw hA (sq_nonneg a) (sq_nonneg w)
  have hM := mul_le_mul_of_nonneg_left hK (sq_nonneg w)
  have hN := mul_le_mul_of_nonneg_left hK (mul_nonneg (sq_nonneg w) (sq_nonneg Z))
  have hP := (mul_le_mul_of_nonneg_left hd ha).trans
    (mul_le_mul_of_nonneg_right hag (by positivity))
  have hQ := (mul_le_mul_of_nonneg_left h₂ hH).trans
    (mul_le_mul_of_nonneg_right h₁ (hH.trans h₁))
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg x),he,hL,hM,hN,hP,hQ]

variable {ν : State} {i n : ℕ} {ρ C Z : ℝ}

private def point (n : ℕ) : Site := Pi.single 0 (n : ℤ)

private theorem geom {i n : ℕ} (h : i ≤ n) :
    let y := point (128*2^n)
    let a := point (2^i)
    (2:ℝ)^i ≤ dist a (y+a) ∧ (2:ℝ)^i ≤ dist y 0 ∧
      (2:ℝ)^i ≤ dist a 0 ∧ (2:ℝ)^i ≤ dist (y+a) 0 ∧
      (2:ℝ)^i ≤ dist a y ∧ (2:ℝ)^i ≤ dist (y+a) y := by

  intro y a
  have ht : (2:ℝ)^i ≤ 2^n := pow_le_pow_right₀ one_le_two h
  have hp : 0 ≤ (2:ℝ)^i := by positivity
  have hy : ‖y‖ = 128*(2:ℝ)^n := by
    exact (axis_norm (128*2^n)).trans (by norm_num)
  have ha : ‖a‖ = (2:ℝ)^i := by
    exact (axis_norm (2^i)).trans (by norm_num)
  have h₁ := norm_le_norm_sub_add y a
  have h₂ := norm_sub_le (y+a) a
  rw [add_sub_cancel_right] at h₂
  rw [dist_comm a (y+a), dist_comm a y]
  simp only [dist_eq_norm, sub_zero, add_sub_cancel_left, add_sub_cancel_right]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [ht,hp,hy,ha,h₁,h₂]

private theorem exchange (hν : Active ν) (h : i ≤ n)
    (h₀ : Axis.Estimate ν ρ (2^n) i Z)
    (hc : 0 < C)
    (hd : let y := point (128*2^n)
          let a := point (2^i)
          mixed ν y 0 a (y+a) ≤ C * width ν ρ i ^ 2 * axial ν (2^(i-4))) :
    amplitude ν (128*2^n)^2 * axial ν (2^i)^2 ≤
      (C+Z^2+1) * width ν ρ i ^ 2 * axial ν (2^n) * axial ν (2^(i-4)) := by
  let y := point (128*2^n)
  let a := point (2^i)
  have ht : (2:ℝ)^i ≤ 2^n := pow_le_pow_right₀ one_le_two h
  have hy : ‖y‖ = 128*(2:ℝ)^n := by
    exact (axis_norm (128*2^n)).trans (by norm_num)
  have ha : ‖a‖ = (2:ℝ)^i := by
    exact (axis_norm (2^i)).trans (by norm_num)

  have hbig : 8*((2^n:ℕ):ℝ) + 64*(2:ℝ)^i ≤ ‖y‖ := by
    rw [Nat.cast_pow,Nat.cast_two,hy]
    linarith only [ht,show 0 ≤ (2:ℝ)^n by positivity]
  have h₁ : fourPoint ν y a 0 0 ≤ Z * axial ν (2^n) * width ν ρ i := by
    rw [fourPoint_swap, fourPoint_comm_right]
    exact h₀ _ _ ha.ge hbig
  have h₂ : fourPoint ν y y 0 (y+a) ≤ Z * axial ν (2^n) * width ν ρ i := by
    rw [Return.Label.center hν, zero_sub, add_sub_cancel_left, fourPoint_comm_right]
    exact h₀ _ _ ha.ge (by rwa [norm_neg])
  have hpos : 0 ≤ fourPoint ν y a 0 0 := by
    rw [fourPoint_swap]
    exact hν.H_nonneg _ _ _
  have hag : axial ν (128*2^n) ≤ axial ν (2^n) :=
    hν.magnetic_order.antitone (Nat.le_mul_of_pos_left _ (by decide))
  have hgh : axial ν (2^n) ≤ axial ν (2^(i-4)) :=
    hν.magnetic_order.antitone (Nat.pow_le_pow_right (by decide) (by omega : i-4 ≤ n))
  have hw : amplitude ν (128*2^n) ≤ width ν ρ i :=
    (hν.amplitude_antitone ((Nat.pow_le_pow_right (by decide) h).trans
      (Nat.le_mul_of_pos_left _ (by decide)))).trans (Long.Range.self_le_dyadicWeight ..)
  have hh := Return.Patch.determinant hν y (y+a) a 0
  rw [show y-(y+a) = -a by abel, sub_zero, sub_zero, show a-(y+a) = -y by abel,
    hν.twoPoint_neg, hν.twoPoint_neg, ← sq, ← sq] at hh

  have he := Return.Patch.six_point hν a (y+a) 0 y
  rw [sub_zero] at he
  have hd' : mixed ν y 0 a (y+a) ≤ C * width ν ρ i ^ 2 * axial ν (2^(i-4)) := hd
  have hg : amplitude ν (128*2^n) ^ 2 = Charge.kernel ν y :=
    Real.sq_sqrt (hν.kernel_pos y).le
  refine algebra (hν.axial_nonneg _) hag hgh hc.le hg.le ?_ hd' hpos h₁ h₂ ?_
  · exact hg.symm.le.trans (pow_le_pow_left₀ (hν.amplitude_pos _).le hw 2)
  exact (mul_le_mul_of_nonneg_left hh (hν.kernel_pos y).le).trans he

theorem rough {ρ : ℝ} (hρ : 0 ≤ ρ) (he : ρ < 3) :
    ∃ F > (0:ℝ), ∀ (β : Band) {i n : ℕ}, 6 ≤ i → i ≤ n →
      let ν := XY.freeState (β : ℝ)
      amplitude ν (128*2^n)^2 * axial ν (2^i)^2 ≤
        F * width ν ρ i ^ 2 * axial ν (2^n) * axial ν (2^(i-4)) := by
  obtain ⟨Z,_,ha⟩ := Axis.uniform hρ he
  obtain ⟨C,hC,hs⟩ := six hρ he
  refine ⟨C+Z^2+1,by positivity,?_⟩
  intro β i n hi h ν
  refine exchange (Active.band β) h (ha β _ _) hC ?_
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := geom h
  exact hs β i hi _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare
