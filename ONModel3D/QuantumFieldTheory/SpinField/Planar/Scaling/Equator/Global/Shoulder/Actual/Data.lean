module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Chord
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The shoulder hypothesis is local to the two open intervals. The
central graph needs only Borel measurability on the specified domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

namespace Actual

variable {S : Finset Sweep.Site → ℝ} {R h K α : ℝ} {g : ℝ → ℝ}

def band (R h : ℝ) (g : ℝ → ℝ) : Set ℂ :=
  {z | |z.re| < R ∧ |z.im-g z.re| < h*R}

def lower (g : ℝ → ℝ) : Set ℂ := {z | z.im < g z.re}

def Smooth (K R : ℝ) (g : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∃ p : ℝ → ℝ, (∀ x ∈ J, HasDerivAt g (p x) x) ∧
    (∀ x ∈ J, |p x| ≤ K) ∧
    ∀ x ∈ J, ∀ y ∈ J, |p x-p y| ≤ K/R*|x-y|

theorem Smooth.edge {J : Set ℝ} {x : ℝ} (h : Smooth K R g J)
    (hK : 0 ≤ K) (hR : 0 < R)
    (hj : ∀ t ∈ Icc (-((1/32)*(2*R))) ((1/32)*(2*R)), x+t ∈ J) :
    Regular .curved (2*K) (2*R) ((1/32)*(2*R)) g x := by
  obtain ⟨p,hd,hp,hl⟩ := h
  refine ⟨fun t => p (x+t),Chord.of_deriv (by positivity) (by positivity)
    (fun t ht => (hd _ (hj t ht)).comp_const_add x t)
    (fun t ht => (hp _ (hj t ht)).trans (by linarith only [hK])) ?_⟩
  intro t ht u hu
  simpa only [add_sub_add_left_eq_sub,show 2*K/(2*R) = K/R by
    field_simp] using hl _ (hj t ht) _ (hj u hu)

structure Data (K R : ℝ) (g : ℝ → ℝ) : Prop where
  measurable : Measurable (fun x : Ioo (-(2*R)) (2*R) => g x)
  height : ∀ x, |x| < 2*R → |g x| ≤ R/2
  left : Smooth K R g (Ioo (-(2*R)) (-R))
  right : Smooth K R g (Ioo R (2*R))

def profile (R : ℝ) (g : ℝ → ℝ) : ℝ → ℝ :=
  (Ioo (-(2*R)) (2*R)).indicator g

theorem same {x : ℝ} (hx : |x| < 2*R) (g : ℝ → ℝ) : profile R g x = g x :=
  indicator_of_mem (abs_lt.mp hx) g

namespace Data

variable (d : Data K R g)
include d

theorem measurable_profile : Measurable (profile R g) := by
  refine measurable_of_restrict_of_restrict_compl
    (measurableSet_Ioo (a := -(2*R)) (b := 2*R)) ?_ ?_
  · change Measurable (fun x : Ioo (-(2*R)) (2*R) => profile R g x)
    have he : (fun x : Ioo (-(2*R)) (2*R) => profile R g x) = fun x : Ioo (-(2*R)) (2*R) => g x :=
      funext fun x => indicator_of_mem x.property g
    rw [he]
    exact d.measurable
  have he : (fun x : ((Ioo (-(2*R)) (2*R))ᶜ : Set ℝ) => profile R g x) = fun _ => (0:ℝ) :=
    funext fun x => indicator_of_notMem x.property _
  change Measurable (fun x : ((Ioo (-(2*R)) (2*R))ᶜ : Set ℝ) => profile R g x)
  rw [he]
  exact measurable_const

theorem cut : Cut (profile R g) (lower (profile R g)) :=
  ⟨measurableSet_lt Complex.continuous_im.measurable
    (d.measurable_profile.comp Complex.continuous_re.measurable),
    fun _ h => h,fun _ h => le_of_lt h⟩

theorem frame (hK : 0 ≤ K) (hR : 0 < R) :
    Frame .curved (2*K) (1/32) 0 (3*R/2) (2*R) (profile R g) := by
  refine ⟨by positivity,by linarith only [hR],by linarith only [hR],?_,?_,?_⟩
  · intro u hu
    rw [Complex.zero_re,sub_zero] at hu
    have h : |u| < 2*R := by linarith only [hu,hR]
    rw [Complex.zero_im,sub_zero,same h]
    exact (d.height u h).trans (by linarith only [hR])
  · have ht := d.left.edge (x := (0:ℂ).re - 3*R/2) hK hR (by
      intro t h
      rw [Complex.zero_re]
      constructor <;> linarith only [h.1,h.2,hR])
    refine ht.congr (by positivity) ?_
    intro u hu
    rw [Complex.zero_re] at hu
    exact same (abs_lt.mpr ⟨by linarith only [(abs_le.mp hu).1,hR],
      by linarith only [(abs_le.mp hu).2,hR]⟩) _
  have ht := d.right.edge (x := (0:ℂ).re + 3*R/2) hK hR (by
    intro t h
    rw [Complex.zero_re]
    constructor <;> linarith only [h.1,h.2,hR])
  refine ht.congr (by positivity) ?_
  intro u hu
  rw [Complex.zero_re] at hu
  exact same (abs_lt.mpr ⟨by linarith only [(abs_le.mp hu).1,hR],
    by linarith only [(abs_le.mp hu).2,hR]⟩) _

end Data
end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
