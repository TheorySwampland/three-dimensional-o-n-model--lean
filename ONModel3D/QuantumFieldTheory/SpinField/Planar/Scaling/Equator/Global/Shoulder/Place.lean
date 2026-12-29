module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Base.Conjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Recenter a chamber at either wall and change the level of its floor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

open scoped ComplexConjugate

variable {S : Finset Sweep.Site → ℝ} {A X : Set ℂ} {f : ℝ → ℝ}
    {p : ℂ → ℂ} {x y l r a b d C s D W L q : ℝ}

inductive Pose (p : ℂ → ℂ) : Prop
  | direct (h : Front.Rigid p)
  | reversed (h : ∃ (v : ℂ) (a : Circle), ∀ z, p z = v + rotation a (conj z))

theorem Pose.window (h : Pose p) (ha : Sweep.Window A) : Sweep.Window (p ⁻¹' A) := by
  cases h with
  | direct hr => exact preimage_window hr ha
  | reversed hr =>
    obtain ⟨v,a,he⟩ := hr
    let g (z : ℂ) := v + rotation a z
    rw [funext he]
    exact Flat.Pairing.reflected_window
      (preimage_window (q := g) ⟨v,a,fun _ => rfl⟩ ha)

theorem Pose.average (h : Pose p) (ht : TranslationInvariant S) (hf : Inner.FlipInvariant S)
    (ha : Sweep.Window A) : Sweep.average S (p ⁻¹' A) = Sweep.average S A := by
  have hw := h.window ha
  cases h with
  | direct hr => exact hr.average ht ha hw (.of_forall fun _ => Iff.rfl)
  | reversed hr =>
    exact Flat.Pairing.motion_average hf ht hr hw ha (.of_forall fun _ => Iff.rfl)

theorem Pose.gain (h : Pose p) (ht : TranslationInvariant S) (hf : Inner.FlipInvariant S)
    (hx : Sweep.Window X) (ha : Sweep.Window A) :
    Rim.Move.gain S (p ⁻¹' X) (p ⁻¹' A) = Rim.Move.gain S X A := by
  unfold Rim.Move.gain
  exact congrArg₂ (· - ·) (h.average ht hf (hx.union ha)) (h.average ht hf (ha.sdiff hx))

def place (x y j : ℝ) (z : ℂ) := Complex.mk (x+j*z.re) (y+z.im)

theorem place_pose (x y : ℝ) {j : ℝ} (hj : j = 1 ∨ j = -1) : Pose (place x y j) := by
  rcases hj with rfl|rfl
  · exact .direct ⟨⟨x,y⟩,1,fun z => by apply Complex.ext <;> simp [place]⟩
  exact .reversed ⟨⟨x,y⟩,-1,fun z => by
    apply Complex.ext <;> simp [place,rotation_apply]⟩

def seen (f : ℝ → ℝ) (x y j : ℝ) (u : ℝ) := f (x+j*u) - y

theorem Cut.placed (ha : Cut f A) (x y j : ℝ) :
    Cut (seen f x y j) (place x y j ⁻¹' A) := by
  have hc : Continuous (place x y j) := by
    have h (z : ℂ) : place x y j z =
        ((x+j*z.re : ℝ) : ℂ) + ((y+z.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [place]
    rw [funext h]
    fun_prop
  refine ⟨ha.measurable.preimage hc.measurable,?_,?_⟩
  · intro z hz
    apply ha.below
    change y+z.im < f (x+j*z.re)
    unfold seen at hz
    linarith only [hz]
  intro z hz
  have h := ha.above _ (show place x y j z ∈ A from hz)
  change y+z.im ≤ f (x+j*z.re) at h
  unfold seen
  linarith only [h]

theorem gain_place (ht : TranslationInvariant S) (hf : Inner.FlipInvariant S)
    (hx : Sweep.Window X) (ha : Cut f A) (hu : ∀ u, f u ≤ C)
    {j : ℝ} (hj : j = 1 ∨ j = -1)
    (hr : ∀ u : ℝ, l < x+j*u ∧ x+j*u < r ↔ a < u ∧ u < b) (d : ℝ) :
    gain S X (under l r d A) =
    gain S (place x y j ⁻¹' X) (under a b (d-y) (place x y j ⁻¹' A)) := by
  have hh : place x y j ⁻¹' under l r d A = under a b (d-y) (place x y j ⁻¹' A) := by
    ext z
    change (l < x+j*z.re ∧ x+j*z.re < r ∧ d < y+z.im ∧ place x y j z ∈ A) ↔
      (a < z.re ∧ z.re < b ∧ d-y < z.im ∧ place x y j z ∈ A)
    simp only [← and_assoc,hr,sub_lt_iff_lt_add']
  rw [← hh]
  exact ((place_pose x y hj).gain ht hf hx (ha.under hu ..)).symm

theorem gain_shift_under (ht : TranslationInvariant S)
    (hx : Sweep.Window X) (ha : Cut f A) (hu : ∀ u, f u ≤ C) (l r d t : ℝ) :
    gain S X (under l r d A) =
    gain S (shift t X) (under l r (d+t) (shift t A)) := by
  have hh : shift t (under l r d A) = under l r (d+t) (shift t A) := by
    ext z
    simp only [shift,under,mem_preimage,mem_ofPred_eq,Complex.sub_re,sub_zero,
      Complex.sub_im,lt_sub_iff_add_lt]
  rw [← hh,gain_shift ht hx (ha.under hu ..)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
