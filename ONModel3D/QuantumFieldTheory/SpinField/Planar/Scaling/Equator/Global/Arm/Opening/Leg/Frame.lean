module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Move
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A tangential step with a strictly smaller successor -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Leg

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)
open Slot Buffer

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {r l e a δ η K b C d : ℝ} {z : ℂ} {ω : Circle × ℂ}

open Slot.Step
variable {A B H G X Z : Set ℂ} {F : Frame}

open Step.Jump
variable {s t : ℝ}

def panel (r s : ℝ) : Frame :=
  ⟨.west, .north, -(4*s*r), r, s*r, 1024*s^2*r,
    fun x => if x < 2*(s*r)/3 then 0 else -(64*s^2*r)⟩

theorem panel_test (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536) :
    Jump.Test (panel r s) := by
  have hm := mul_le_mul_of_nonneg_right hu (mul_pos hs hr).le
  refine ⟨mul_pos hs hr, show 0 < 1024*s^2*r by positivity, ?_, -(64*s^2*r),?_,fun _ => rfl⟩
  · simp only [panel]
    linarith only [hm,mul_pos hs hr]
  rw [abs_neg,abs_of_pos (by positivity : 0 < 64*s^2*r)]
  simp only [panel]
  linarith only [mul_pos (sq_pos_of_pos hs) hr]

theorem zone (r s : ℝ) (z : ℂ) :
    z ∈ (panel r s).zone ↔ 2*s*r < z.re ∧ z.re < 6*s*r ∧ |z.im-r| < 8*s*r := by
  simp only [Frame.zone,panel,Frame.x,Frame.y,along,rise,mem_ofPred_eq,abs_lt]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  rintro ⟨h₁,h₂,h₃,h₄⟩
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

theorem high (hz : z ∈ (panel r s).zone) :
    z.im < r + 8*s*r := by linarith only [(abs_lt.mp ((zone ..).mp hz).2.2).2]

theorem strip (r s : ℝ) (z : ℂ) :
    |(panel r s).x z| < (panel r s).R ↔ 3*s*r < z.re ∧ z.re < 5*s*r := by
  simp only [panel,Frame.x,along,abs_lt]
  constructor <;> intro h <;> constructor <;> linarith only [h]

theorem low_level (hz : z.re ≤ 3*s*r) (hs : 0 < s) (hr : 0 < r) :
    (panel r s).graph ((panel r s).x z) = -(64*s^2*r) := by
  simp only [panel,Frame.x,along]
  exact ite_eq_right (by linarith only [hz,mul_pos hs hr])

theorem high_level (hz : 5*s*r ≤ z.re) (hs : 0 < s) (hr : 0 < r) :
    (panel r s).graph ((panel r s).x z) = 0 := by
  simp only [panel,Frame.x,along]
  exact ite_eq_left (by linarith only [hz,mul_pos hs hr])

theorem level (r s : ℝ) (hr : 0 < r) (z : ℂ) :
    (panel r s).graph ((panel r s).x z) ∈ Icc (-(64*s^2*r)) 0 := by
  simp only [panel,mem_Icc]
  have hh : 0 ≤ 64*s^2*r := by positivity
  split <;> constructor <;> linarith only [hh]

theorem band (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536)
    (hx : 3*s*r < z.re) (hx' : z.re < 5*s*r)
    (hy : |z.im-r| ≤ 900*s^2*r) : z ∈ (panel r s).band := by
  have hh := mul_pos (sq_pos_of_pos hs) hr
  have hn := mul_le_mul_of_nonneg_right hu (mul_pos hs hr).le
  refine ⟨(zone ..).mpr ⟨?_,?_,?_⟩,(strip ..).mpr ⟨hx,hx'⟩,?_⟩
  · linarith only [hx,mul_pos hs hr]
  · linarith only [hx',mul_pos hs hr]
  · linarith only [hy,hn,hh]
  change |z.im-r-(panel r s).graph ((panel r s).x z)| < 1024*s^2*r
  obtain ⟨h₁,h₂⟩ := level r s hr z
  exact abs_lt.mpr ⟨by linarith only [h₂,neg_le_abs (z.im-r),hy,hh],
    by linarith only [h₁,le_abs_self (z.im-r),hy,hh]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Leg
end
