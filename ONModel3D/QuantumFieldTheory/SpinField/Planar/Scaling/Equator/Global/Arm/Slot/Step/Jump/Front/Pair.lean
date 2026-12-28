module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Weak
import Mathlib.Tactic.Linarith

/-! # A larger centered interval for the paired row integral

A single side may have a corner on the edge of the moving
interval. The two orientations must be paired before enlarging
the interval into the flat margins. -/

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

def coupled (S : Finset Sweep.Site → ℝ) (R : ℝ) (g : ℝ → ℝ) (t y : ℝ) :=
  density S R g t y + density S R (turn g) (-t) (-y)

theorem nonneg (hs : StripEntropy S b) (he : ExteriorMonotone S)
    (hg : Simple R e g) (t y : ℝ) : 0 ≤ coupled S R g t y := by
  let B := lane R (turn g) (-t)
  let A := (fun z : ℂ => -z) ⁻¹' B
  have ha : MeasurableSet A := (measurable_lane R hg.turn.measurable (-t)).preimage
    measurable_neg
  have hd : Disjoint (lane R g t) A := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    have h' : translate R (turn g) (-t) (-z).im < (-z).re := hz'.2
    rw [Complex.neg_re,Complex.neg_im,translate_turn,neg_lt_neg_iff] at h'
    exact not_lt_of_ge hz.2.le h'
  let x := Complex.mk (translate R g t y) y
  have hm : ∀ w, rotation (-1) w + 0 ∈ B ↔ w ∈ A := by
    intro w
    simp only [rotation_apply,Circle.coe_neg,Circle.coe_one,neg_mul,one_mul,add_zero]
    rfl
  have hu := weak hs he (measurable_lane R hg.measurable t) ha hd x
  rw [← TwoSided.inside_motion S (-1) 0 hm x] at hu
  have hx : rotation (-1) x + 0 = Complex.mk (translate R (turn g) (-t) (-y)) (-y) := by
    rw [translate_turn,rotation_apply,Circle.coe_neg,Circle.coe_one,neg_mul,one_mul,add_zero]
    rfl
  rw [hx] at hu
  exact hu

theorem row_reverse (hb : SiteBound S b) (hg : Measurable g) (R t r : ℝ) :
    IntegrableOn (fun y => density S R g (-t) (-y)) (Ioo (-r) r) := by
  have h₀ : Measurable (fun y : ℝ => (-t,-y)) := measurable_const.prodMk measurable_neg
  have h := (measurable_density S R hg).comp h₀
  simp only [Function.comp_def,Function.uncurry] at h
  exact Integrable.of_bound h.aestronglyMeasurable b (.of_forall fun _ => by
    rw [Real.norm_eq_abs]
    exact TwoSided.inside_bound hb _ _)

theorem coupled_eq (hb : SiteBound S b) (hg : Simple R e g) (hr : 0 < r) (t : ℝ) :
    (∫ y in Ioo (-r) r, coupled S R g t y) =
      total S R g t r + total S R (turn g) (-t) r := by
  unfold coupled total
  rw [integral_add (row_integrable hb hg.measurable R t r)
    (row_reverse hb hg.turn.measurable R t r),reflect hr]

theorem widen (hs : StripEntropy S b) (he : ExteriorMonotone S)
    (hR : 0 < R) (hg : Simple R e g) (t : ℝ) :
    total S R g t R + total S R (turn g) (-t) R ≤
      total S R g t (3*R/2) + total S R (turn g) (-t) (3*R/2) := by
  rw [← coupled_eq hs.site hg hR t,← coupled_eq hs.site hg (by positivity) t]
  have hi : IntegrableOn (coupled S R g t) (Ioo (-(3*R/2)) (3*R/2)) :=
    (row_integrable hs.site hg.measurable R t _).add
      (row_reverse hs.site hg.turn.measurable R t _)
  refine setIntegral_mono_set hi (.of_forall (nonneg hs he hg t)) (.of_forall fun y hy => ?_)
  exact ⟨by linarith only [hy.1,hR],by linarith only [hy.2,hR]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front
end
