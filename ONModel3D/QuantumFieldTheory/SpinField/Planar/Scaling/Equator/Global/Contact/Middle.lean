module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Graph.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The terminal part of the right wing fits into a single frame.
After a quarter turn its thickness is just the length of the arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open Set MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot
open Rim.Move (Pull)

namespace Middle

variable {S : Finset Sweep.Site → ℝ} {M r v w α p₀ C : ℝ} {z : ℂ}

def turn (z : ℂ) : ℂ := ⟨z.im,-z.re⟩

theorem rigid : Step.Jump.Front.Rigid turn := by
  let i : Circle := ⟨-Complex.I,by
    change -Complex.I ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_neg,Complex.norm_I]⟩
  refine ⟨0,i,fun z => ?_⟩
  rw [zero_add,rotation_apply,show (i : ℂ) = -Complex.I from rfl]
  apply Complex.ext <;> simp [turn]

theorem frame (hr : 0 < r) :
    Shoulder.Frame .curved 10000 (1/2048) ⟨0,r⟩ (r/3) (2*r/5) (Graph.arc r) := by
  have hL : 0 < 2*r/5 := by positivity
  have hu : 2*r/5 ≤ r := by linarith only [hr]
  refine ⟨hL,by linarith only [hr],by linarith only [hr],?_,
    Graph.arc_regular hr hL hu ?_,Graph.arc_regular hr hL hu ?_⟩
  · intro x hx
    change |x-0| ≤ _ at hx
    rw [sub_zero] at hx
    have h₁ : |x| ≤ r/2 := by linarith only [hr,hx]
    have h₂ : 3*r/5 ≤ Graph.arc r x :=
      Real.le_sqrt_of_sq_le (by
        nlinarith only [sq_pos_of_pos hr,sq_abs x,pow_le_pow_left₀ (abs_nonneg x) h₁ 2])
    have h₃ : Graph.arc r x ≤ r := chord_le (by linarith only [h₁,hr] : |x| < r)
    change |Graph.arc r x - r| ≤ 2*r/5
    exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₃,hr]⟩
  all_goals
    intro u ha
    simp only [mem_Icc] at ha
    exact abs_le.mpr ⟨by linarith only [ha.1,hr],by linarith only [ha.2,hr]⟩

theorem chord_eq (r : ℝ) (z : ℂ) : chord r (turn z).im = Graph.arc r z.re := by
  simp [turn,chord,Graph.arc]

theorem active (hr : 0 < r) (hv : 0 < v) (hu : v ≤ 1/100)
    (hz : turn z ∈ right r v (24/25)) :
    |z.re-0| ≤ r/3 - 2*(1/2048)*(2*r/5) ∧
    |z.im - Graph.arc r z.re| ≤ (2560*v)*(2*r/5) := by
  obtain ⟨⟨⟨hy,_,h⟩,hn⟩,hx⟩ := hz
  change |(-z.re)| < r at hy
  rw [abs_neg] at hy
  rw [chord_eq] at h
  change z.im < v*r + Graph.arc r z.re at h
  change 24/25*r ≤ z.im at hx
  have hb : Graph.arc r z.re ≤ z.im := by
    by_contra! he
    apply hn
    rw [D,mem_tube,chord_eq]
    exact ⟨by simpa [turn] using hy,by
      change 0 - Graph.arc r z.re < z.im
      linarith only [hx,hr,he],by simpa [turn] using he⟩
  constructor
  · have hp : 19*r/20 ≤ Graph.arc r z.re := by
      linarith only [hx,h,mul_le_mul_of_nonneg_right hu hr.le]
    have hsq : Graph.arc r z.re ^ 2 = r^2-z.re^2 :=
      Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq.mpr (hy.le.trans (le_abs_self _))))
    have hsmall : |z.re| ≤ 8*r/25 := by
      by_contra! he
      nlinarith only [hsq,sq_abs z.re,sq_pos_of_pos hr,
        pow_le_pow_left₀ (by positivity) hp 2,
        pow_lt_pow_left₀ he (by positivity) (by norm_num : 2 ≠ 0)]
    rw [sub_zero]
    linarith only [hsmall,hr]
  rw [abs_of_nonneg (sub_nonneg.mpr hb)]
  linarith only [h,mul_pos hv hr]

theorem inside (hr : 0 < r)
    (hz : z ∈ Shoulder.box ⟨0,r⟩ (r/3) (2*(2*r/5))) :
    0 < z.im ∧ |z.re| < r := by
  change |z.re - 0| < r/3 ∧ |z.im - r| < 2*(2*r/5) at hz
  rw [sub_zero] at hz
  exact ⟨by linarith only [(abs_lt.mp hz.2).1,hr],by linarith only [hz.1,hr]⟩

theorem estimate (hs : StripEntropy S M) (he : ExteriorMonotone S)
    (hl : Local S α p₀ C) (hr : 0 < r) (hv : 0 < v) (hu : v ≤ 1/100)
    (hp : 2560*v ≤ p₀) (w : ℝ) :
    charge S (right r v (24/25)) (D r) (front r w) ≤ C*(2560*v)^α := by
  refine local_bound hs.submod he hl ⟨by positivity,hp⟩ (frame hr)
    (Graph.measurable_arc r) (Rim.Move.pull_rigid hs.translate rigid)
    (window_right ..) (window_D ..) (window_front ..)
    (disjoint_left.mpr fun _ hz hh => hh.1.2 hz)
    (disjoint_left.mpr fun _ hz hh => (Slice.back_pos hz.1).not_gt (Slice.front_neg hh))
    (fun _ hz => active hr hv hu hz) ?_ ?_
  · intro z hz
    obtain ⟨hx,hy⟩ := inside hr hz
    rw [D,mem_tube,chord_eq]
    simp only [turn,abs_neg,zero_add]
    exact ⟨fun h => h.2.2,fun h => ⟨hy,by linarith only [h,hx],h⟩⟩
  intro z hz h
  exact (inside hr hz).1.not_gt (Slice.front_neg h)

end Middle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end
