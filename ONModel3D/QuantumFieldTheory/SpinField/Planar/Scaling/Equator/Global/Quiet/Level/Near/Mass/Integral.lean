module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Mass.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrating the two reflected errors at once retains their
cancellation in the equatorial strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Mass

open Critical Critical.Interaction Filter Real Set MeasureTheory
open Split (inside face flux)
open QFTInfra.Foundation (Point)
open Seam (Uniform Modulus)
open Mean (profile)
open scoped Topology

variable {a b d K T s ε κ c r t B E E₁ E₂ p : ℝ} {f : ℝ → ℝ} {x y : Point 2}

open Collar (shape Control)

def backCost (K T s E E₁ E₂ p : ℝ) :=
  2*π*(2*T*(K*(2*E))*(4*π*2) + 2*T*bandCost K s E₁ E₂ p*(4*π*(16*s)))

theorem major_integrable (hs : s ≤ 1/8) (K T E E₁ E₂ p : ℝ) :
    Integrable (major K T s E E₁ E₂ p) :=
  ((integrable (a := 0) le_rfl 2).const_mul _).add
    ((integrable (by linarith only [hs] : 0 ≤ 2-16*s) 2).const_mul _)

theorem integrate (hs : 0 < s) (hs' : s ≤ 1/8) (K T E E₁ E₂ p : ℝ) :
    2*π * (∫ x, major K T s E E₁ E₂ p x) = backCost K T s E E₁ E₂ p := by
  have ha : 0 ≤ 2-16*s := by linarith only [hs']
  unfold major
  rw [integral_add ((integrable (a := 0) le_rfl 2).const_mul _)
    ((integrable ha 2).const_mul _),integral_const_mul,integral_const_mul,mass le_rfl zero_le_two,
    mass ha (by linarith only [hs] : 2-16*s ≤ 2),sub_zero,sub_sub_cancel]
  rfl

theorem accumulate {X Y Z x y z C B : ℝ}
    (h₁ : |X-x| ≤ C) (h₂ : |Y-y| ≤ C) (h₃ : |Z-z| ≤ C) (he : |x+y-2*z| ≤ B) :
    |X+Y-2*Z| ≤ 4*C+B := by
  rw [abs_le] at h₁ h₂ h₃ he ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,he.1,he.2]

variable {Q : FieldLaw 2} {Δ A : ℝ}
    {hu : Stress.UnitCovariance (Q.map fun w => a • w) Δ}
local notation "d₀" => (3-Δ)
local notation "V" => Split.Reading hu A T
local notation "P₀" => Band.pressure hu A

theorem back (h : Uniform d₀ κ K) (hc : |c| ≤ κ) (hs : 0 < s) (hs' : s ≤ 1/8)
    (hT : 0 < T) (hε : 0 < ε) (hE : 0 ≤ E)
    (v : V (shape d₀ c s)) (v' : V (shape d₀ (-c) s)) (w : V (cap d₀ 0))
    (hv : Smooth K s ε v) (hv' : Smooth K s ε v') (hw : Smooth K s ε w)
    (he : Control s E E₁ E₂ (profile v.φ ε) (profile v'.φ ε) (profile w.φ ε)) :
    |flux v+flux v'-2*flux w| ≤ 4*cost K T s ε P₀ + backCost K T s E E₁ E₂ P₀ := by
  have hb (x : Point 2) : |profile w.φ ε x| ≤ P₀ :=
    (Mean.profile_bound w.φ hε x).trans w.bound
  have hi := hv.finite.add hv'.finite
  have hj := hw.finite.const_mul 2
  have hh := abs_integral_le_integral_abs.trans (integral_mono (hi.sub hj).abs
    (major_integrable hs' K T E E₁ E₂ P₀)
    (reflected h hc hs hs' hT hE (abs_nonneg _) he hb))
  rw [Pi.sub_def,integral_sub hi hj,Pi.add_def,integral_add hv.finite hv'.finite,integral_const_mul] at hh
  refine accumulate hv.bound hv'.bound hw.bound ?_
  rw [← mul_add,mul_left_comm (2:ℝ) (2*π),← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (integrate hs hs' _ _ _ _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Mass
end
