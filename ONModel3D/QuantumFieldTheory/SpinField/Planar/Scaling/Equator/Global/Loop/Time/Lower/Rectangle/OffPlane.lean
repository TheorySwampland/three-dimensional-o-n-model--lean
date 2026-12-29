module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Separated
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two fixed open boxes contain the retained observations and are
separated from the whole true-spin plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Finset Real StatisticalMechanics Critical QFTInfra.Foundation
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery (location)
open Recovery.Block.Placement (inside)
open Recovery.Block.Cover (mem_cube)
open Recovery.Block.Unit (Rectangular)

theorem off_plane_boxes {J C : ℕ} (hJ : 0 < J) (hC : 1 ≤ C) {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1) :
    ∃ (D E : Set (Point 2)) (ℓ : ℝ), 0 < ℓ ∧ Rectangular D ∧ Rectangular E ∧
      (∀ y ∈ D, ∀ z ∈ E ∪ {x : Point 2 | x 0 = 0}, ℓ ≤ dist y z) ∧
      (∀ y ∈ E, ∀ z ∈ D ∪ {x : Point 2 | x 0 = 0}, ℓ ≤ dist y z) ∧
      ∀ (N : ℝ) (hN : 0 < N), (J:ℝ) ≤ N →
      let r := ⌊N/(J:ℝ)⌋₊
      let a : Spacing := ⟨N⁻¹, inv_pos.mpr hN⟩
      ∀ x ∈ move 0 (box (C*r)), w*((C*r : ℕ):ℝ) < |(x 0:ℝ)| →
        location a x ∈ D ∪ E := by
  have hJ' : (0:ℝ) < J := Nat.cast_pos.mpr hJ
  have hC' : (0:ℝ) < C := Nat.cast_pos.mpr (by omega)
  let ℓ := w*(C:ℝ)/(2*(J:ℝ))
  let b := (C:ℝ)/(J:ℝ)+1
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hℓb : ℓ < b := by
    have h := mul_le_mul_of_nonneg_right hw' hC'.le
    have h' : ℓ ≤ (C:ℝ)/(J:ℝ) := by
      dsimp [ℓ]
      rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2*(J:ℝ)) hJ']
      nlinarith only [h, mul_pos hC' hJ']
    dsimp [b]
    linarith only [h']
  have hb : -b < b := by linarith only [hℓ,hℓb]
  let u : Point 2 := ![ℓ,-b,-b]
  let v : Point 2 := ![b,b,b]
  let u' : Point 2 := ![-b,-b,-b]
  let v' : Point 2 := ![-ℓ,b,b]
  let D := inside u v
  let E := inside u' v'
  have hcoord (y z : Point 2) : |y 0 - z 0| ≤ dist y z := by
    rw [dist_eq_norm]
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (y-z) (0 : Fin 3)
  refine ⟨D,E,ℓ,hℓ,⟨u,v,fun j => ?_,.inl rfl⟩,⟨u',v',fun j => ?_,.inl rfl⟩,?_,?_,?_⟩
  · fin_cases j <;> simp [u,v,hℓb,hb]
  · fin_cases j <;> simp [u',v',hℓb,hb]
  · intro y hy z hz
    have hyl : ℓ < y 0 := (hy 0).1
    have hzn : z 0 ≤ 0 := by
      rcases hz with hz | hz
      · have h : z 0 < -ℓ := (hz 0).2
        linarith only [h,hℓ]
      exact hz.le
    exact (show ℓ ≤ |y 0-z 0| from (by linarith only [hyl,hzn] : ℓ ≤ y 0-z 0).trans (le_abs_self _)).trans (hcoord y z)
  · intro y hy z hz
    have hyl : y 0 < -ℓ := (hy 0).2
    have hzp : 0 ≤ z 0 := by
      rcases hz with hz | hz
      · have h : ℓ < z 0 := (hz 0).1
        exact hℓ.le.trans h.le
      exact hz.ge
    exact (show ℓ ≤ |y 0-z 0| from (by linarith only [hyl,hzp] : ℓ ≤ -(y 0-z 0)).trans (neg_le_abs _)).trans (hcoord y z)
  · intro N hN hJN r a x hx hx₀
    have hr : (r:ℝ) ≤ N/(J:ℝ) := Nat.floor_le (div_nonneg hN.le hJ'.le)
    have hr₀ : (1:ℝ) ≤ r := by
      exact_mod_cast Nat.floor_pos.mpr ((one_le_div hJ').mpr hJN)
    have hr₂ : N/(J:ℝ) ≤ 2*(r:ℝ) :=
      (Nat.lt_floor_add_one (N/(J:ℝ))).le.trans (by linarith only [hr₀])
    have htop : N⁻¹*((C*r : ℕ):ℝ) ≤ (C:ℝ)/(J:ℝ) := by
      rw [← div_eq_inv_mul]
      apply (div_le_iff₀ hN).mpr
      push_cast
      calc
        _ ≤ (C:ℝ)*(N/(J:ℝ)) := mul_le_mul_of_nonneg_left hr hC'.le
        _ = _ := by ring
    have hbottom : ℓ ≤ N⁻¹*(w*((C*r : ℕ):ℝ)) := by
      rw [← div_eq_inv_mul]
      apply (le_div_iff₀ hN).mpr
      push_cast
      dsimp [ℓ]
      calc
        _ = (w*(C:ℝ)/2)*(N/(J:ℝ)) := by ring
        _ ≤ (w*(C:ℝ)/2)*(2*(r:ℝ)) := mul_le_mul_of_nonneg_left hr₂ (by positivity)
        _ = _ := by ring
    have hbound (j : Fin 3) : |location a x j| < b := by
      have hi := mem_cube.mp hx j
      have hi' : |(x j:ℝ)| ≤ ((C*r : ℕ):ℝ) := by
        have he : -((C*r : ℕ):ℤ) ≤ x j ∧ x j ≤ (C*r : ℕ) := by simpa using hi
        exact_mod_cast abs_le.mpr he
      change |N⁻¹*(x j:ℝ)| < b
      rw [abs_mul,abs_of_pos (inv_pos.mpr hN)]
      exact ((mul_le_mul_of_nonneg_left hi' (inv_nonneg.mpr hN.le)).trans htop).trans_lt (lt_add_one _)
    have haway : ℓ < |location a x 0| := by
      change ℓ < |N⁻¹*(x 0:ℝ)|
      rw [abs_mul,abs_of_pos (inv_pos.mpr hN)]
      exact hbottom.trans_lt (mul_lt_mul_of_pos_left hx₀ (inv_pos.mpr hN))
    have hs (j : Fin 3) := abs_lt.mp (hbound j)
    rcases lt_abs.mp haway with ha | ha
    · left
      intro j
      fin_cases j
      · exact ⟨ha,(hs 0).2⟩
      · exact hs 1
      · exact hs 2
    · right
      intro j
      fin_cases j
      · exact ⟨(hs 0).1,by change location a x 0 < -ℓ; linarith only [ha]⟩
      · exact hs 1
      · exact hs 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
