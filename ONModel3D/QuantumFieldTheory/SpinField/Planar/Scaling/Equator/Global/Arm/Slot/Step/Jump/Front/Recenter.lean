module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Margin
import Mathlib.Tactic.Linarith

/-! # The centered integral in the downward front coordinate

Translate the observation by two radii and reverse the
integration coordinate. The widened central interval leaves a
half-radius of flat margin at both ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R e x y t u : ℝ} {F : Frame} {g : ℝ → ℝ}

open Inner.Polygon (rootCost)

def edgeRead (S : Finset Sweep.Site → ℝ) (R : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  rootCost S (Shoulder.Corner.front (4*R) f) (Complex.mk (-f x) (-x))

theorem align (S : Finset Sweep.Site → ℝ) (R t : ℝ) (g : ℝ → ℝ) (y : ℝ) :
    density S R g t y = edgeRead S R (profile R g t) (2*R-y) := by
  have hw (w : ℂ) :
      w + Complex.mk 0 (-(2*R)) ∈ Shoulder.Corner.front (4*R) (profile R g t) ↔
        w ∈ lane R g t := by
    have hh : -(w.im + -(2*R)) ∈ Ioo (0:ℝ) (4*R) ↔ |w.im| < 2*R := by
      rw [mem_Ioo,abs_lt]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]
    simp only [Shoulder.Corner.front,profile,lane,mem_ofPred_eq,Complex.add_re,Complex.add_im,add_zero,hh,
      neg_neg,show 2*R - -(w.im + -(2*R)) = w.im by ring]
  have he : Complex.mk (-profile R g t (2*R-y)) (-(2*R-y)) =
      Complex.mk (translate R g t y) y + Complex.mk 0 (-(2*R)) := by
    apply Complex.ext <;> simp [profile]
    ring
  rw [edgeRead,he]
  exact (TwoSided.inside_translate S _ hw _).symm

theorem centered (S : Finset Sweep.Site → ℝ) (hR : 0 < R) (g : ℝ → ℝ) (t : ℝ) :
    total S R g t (3*R/2) =
      ∫ y in Ioo (R/2) (7*R/2), edgeRead S R (profile R g t) y := by
  have h := intervalIntegral.integral_comp_sub_left (a := -(3*R/2)) (b := 3*R/2)
    (edgeRead S R (profile R g t)) (2*R)
  rw [show 2*R-3*R/2 = R/2 by ring,show 2*R - -(3*R/2) = 7*R/2 by ring,
    intervalIntegral.integral_of_le (by linarith only [hR] : -(3*R/2) ≤ 3*R/2),
    intervalIntegral.integral_of_le (by linarith only [hR] : R/2 ≤ 7*R/2)] at h
  rw [total,setIntegral_congr_set Ioo_ae_eq_Ioc,setIntegral_congr_set Ioo_ae_eq_Ioc,← h]
  exact integral_congr_ae (Eventually.of_forall (align S R t g))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front
end
