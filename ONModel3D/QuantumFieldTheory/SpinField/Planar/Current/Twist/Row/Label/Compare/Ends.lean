module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Price

/-! For a separated word, use the actual axial value at one
sixteenth of the separation as the price of the two ordinary ends. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare

open StatisticalMechanics.PhaseDiagram NonGaussian NonGaussian.NearLeg
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open Bridge
open Scaling.Collision (State)

open Ratio.Window (Ends Balanced)
open NearLeg.Mirror (tip)

variable {ν : State} {ρ Z : ℝ} {i : ℕ}
    {a b : Site} {S : Finset Site}

theorem ends (hν : Active ν) (hZ : 1 ≤ Z)
    (h : ∀ R j, Axis.Estimate ν ρ R j Z)
    (hi : 6 ≤ i) (hab : (2:ℝ)^i ≤ dist a b)
    (hs : ∀ y ∈ S, (2:ℝ)^i ≤ dist a y ∧ (2:ℝ)^i ≤ dist b y) :
    Ends ν ρ (i-2) a b S (Z * axial ν (2^(i-4))) := by
  have hz := zero_lt_one.trans_le hZ
  have hga := hν.axial_pos (2^(i-4))
  have hp : 0 < (2:ℝ)^i := by positivity
  have hi₂ : 4*(2:ℝ)^(i-2) = 2^i := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_add,Nat.add_sub_of_le (by omega : 2 ≤ i)]
  have hi₄ : 16*(((2:ℕ)^(i-4):ℕ):ℝ) = 2^i := by
    rw [Nat.cast_pow,Nat.cast_two,show (16:ℝ) = 2^4 by norm_num,← pow_add,
      Nat.add_sub_of_le (by omega : 4 ≤ i)]
  have hj {j : ℕ} (hj : 64*2^j ≤ 2^(i-2)) :
      64*(2:ℝ)^j ≤ 2^(i-2) := by exact_mod_cast hj
  have aux {y : Site} (hy : (2:ℝ)^i ≤ 8 * dist b y) :
      twoPoint ν (b-y) ≤ Z * axial ν (2^(i-4)) := by
    rw [dist_eq_norm] at hy
    exact (hν.magnetic_order.le_axis (v := 2^(i-4))
      (by linarith only [hy,hi₄,hp])).trans (le_mul_of_one_le_left hga.le hZ)

  have hu := aux (y := a) (by rw [dist_comm]; linarith only [hp,hab])
  refine ⟨by positivity,dist_pos.mp (hp.trans_le hab),
    fun y hy => by linarith only [hp,hi₂,(hs y hy).1],
    fun y hy => by linarith only [hp,hi₂,(hs y hy).2],
    hu,fun y hy => aux (by linarith only [hp,(hs y hy).2]),?_,?_⟩
  · rintro j hji z (rfl|⟨y,hy,hz'⟩)
    · exact hu
    apply aux
    have h₁ := dist_triangle b z y
    have h₂ := hz'.dist_le
    rw [Nat.cast_pow,Nat.cast_two] at h₂
    linarith only [hp,hi₂,(hs y hy).2,hj hji,h₁,h₂]
  · intro j hji y hy t
    rw [fourPoint_comm_right, Return.Label.center hν, mul_comm (width ..)]
    have hv : (2:ℝ)^j ≤ ‖tip (2^j) t y-y‖ := by
      rw [← dist_eq_norm, Mirror.tip_dist,Nat.cast_pow,Nat.cast_two]
    exact h _ j _ _ hv (by
      rw [← dist_eq_norm]
      linarith only [(hs y hy).2,hj hji,hi₂,hi₄,hp])

theorem balanced (hρ : 0 ≤ ρ) (hh : ρ < 3) (m D : ℕ) :
    ∃ C > (0:ℝ), ∀ (β : Band) (i : ℕ), 6 ≤ i →
      let ν := XY.freeState (β : ℝ)
      ∀ (a b : Site) (S : Finset Site), (2:ℝ)^i ≤ dist a b →
      (∀ y ∈ S, (2:ℝ)^i ≤ dist a y ∧ (2:ℝ)^i ≤ dist b y) →
      ∀ l : ℕ, 1 ≤ l → l ≤ D*2^i → Balanced ν a b S m l
        (C * budget ν ρ i ^ m * ((l:ℝ)^(-ρ))^m * axial ν (2^(i-4))) := by
  obtain ⟨Z,hZ,h⟩ := Axis.uniform hρ hh
  obtain ⟨K,hK,hk⟩ := Ratio.Window.separated_charge hρ m (D*4)
  have hz := zero_lt_one.trans_le hZ
  refine ⟨K*Z,by positivity,?_⟩
  intro β i hi ν a b S hab hs l hl hu
  have hj : l ≤ D*4*2^(i-2) := by
    rw [mul_assoc, show (4:ℕ) = 2^2 by decide,← pow_add,Nat.add_sub_of_le (by omega : 2 ≤ i)]
    exact hu
  have hν := Active.band β
  have he := hk β (ends hν hZ (h β) hi hab hs) l hl hj
  apply (he.mono ?_).2
  have h₀ := hν.axial_pos (2^(i-4))
  have hp := Ratio.Window.budget_pos hν ρ (i-2)
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le
      (budget_mono _ _ (Nat.sub_le i 2)) m) hK.le) (by positivity)) (by positivity)).trans_eq ?_
  dsimp [ν]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare
