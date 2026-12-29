module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Slide
import Mathlib.Tactic.Linarith

/-! Put a test on either side of the moving graph between two complete
profiles at a distance of twice its height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

open Arm.Slot (charge)
variable {S : Finset Sweep.Site → ℝ} {A C X P Y : Set ℂ} {f : ℝ → ℝ}
    {L q W b d e D t : ℝ}

structure Track (L q W : ℝ) (f : ℝ → ℝ) (X : Set ℂ) : Prop where
  pos : 0 < L
  thick : 0 < q
  thin : q ≤ 1/64
  width : W ≤ 6*L
  bound : ∀ x : ℝ, |f x| ≤ 9*L/8
  window : Sweep.Window X
  test : ∀ z ∈ X, 0 < z.re ∧ z.re < W ∧ |z.im - f z.re| ≤ q*L

namespace Track

variable (h : Track L q W f X)
include h

theorem cap (x : ℝ) : f x ≤ 9*L/8 := (abs_le.mp (h.bound x)).2

theorem high (z : ℂ) (hz : z ∈ X) : -(3*L/2) < z.im ∧ z.im < 3*L/2 := by
  obtain ⟨hu,hv⟩ := abs_le.mp (h.bound z.re)
  obtain ⟨hl,hr⟩ := abs_le.mp (h.test z hz).2.2
  have hq := mul_le_mul_of_nonneg_right h.thin h.pos.le
  constructor <;> linarith only [hu,hv,hl,hr,hq,h.pos]

theorem shifted (t : ℝ) (z : ℂ) (hz : z ∈ shift (t*L) X) :
    0 < z.re ∧ z.re < W ∧ |z.im - (f z.re + t*L)| ≤ q*L := by
  have hm := h.test _ (show z-⟨0,t*L⟩ ∈ X from hz)
  simpa only [Complex.sub_re,sub_zero,Complex.sub_im,sub_sub,add_comm (t*L)]
    using hm

theorem bracket (hs : Submodular S) (hc : Cut f A)
    (hb : b ≤ -(2*L)) (ht : |t| ≤ 1/8)
    (hy : Sweep.Window Y) (hp : Sweep.Window P)
    (hY : ∀ z ∈ Y, z ∈ P)
    (hP : ∀ z ∈ P, 0 < z.re → z.re < W → z.im ≤ b) :
    debit S (shift (t*L) X) (swept W b L A t) Y ≤
      reading S W b L A P (t+2*q) - reading S W b L A P (t-2*q) := by
  have hq := mul_pos h.thick h.pos
  have hh := mul_le_mul_of_nonneg_right h.thin h.pos.le
  have hmin := mul_le_mul_of_nonneg_right (abs_le.mp ht).1 h.pos.le
  refine Rim.Band.bracket hs (window_shift h.window _)
    ((hc.sweep h.cap ..).sdiff (window_shift h.window _)) hy hp
    (hc.sweep h.cap ..) (hc.sweep h.cap ..) ?_ ?_ ?_ (.of_forall hY)
  · intro z hz
    refine ⟨hc.mono h.pos W b (by linarith only [h.thick]) hz,fun hu => ?_⟩
    have ha := (hc.shifted _).above _ hz.2.2.2
    have hl := (abs_le.mp (h.shifted _ _ hu).2.2).1
    linarith only [ha,hl,hq]
  · rintro z (hz|hz)
    · exact hc.mono h.pos W b (by linarith only [h.thick]) hz.1
    obtain ⟨hx,hw,hs'⟩ := h.shifted _ _ hz
    obtain ⟨hl,hu⟩ := abs_le.mp hs'
    refine ⟨hx,hw,?_,(hc.shifted _).below z ?_⟩
    · linarith only [hb,hmin,hl,hh,(abs_le.mp (h.bound z.re)).1,h.pos]
    · linarith only [hu,hq]
  exact disjoint_left.mpr fun z hz hu => (hP _ hu hz.1 hz.2.1).not_gt hz.2.2.1

end Track

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
