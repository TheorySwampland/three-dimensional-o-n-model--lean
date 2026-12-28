module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Model

/-!
# Signed and pinned densities on both sides of an interface

All densities are measured against the same product Haar law.
Coordinates replaced by fixed angles remain independent dummy variables.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge MeasureTheory
open StatisticalMechanics.LayerBridge.Twist (pinned fixAngles)

variable {V : Type} [Fintype V] {W F : Reading V}

def mass (W : Reading V) : ℝ := ∫ z, W z ∂XY.product V

theorem Ferro.mass_pos (h : Ferro W) : 0 < mass W := Twist.total_pos h.continuous h.pos

def normalized (W : Reading V) : Reading V := fun z => W z / mass W

def signedLaw (W F : Reading V) : Reading V := fun z => F z * W z / mass W

theorem continuous_normalized (h : Continuous W) : Continuous (normalized W) := h.div_const _

theorem continuous_signedLaw (h : Continuous W) (hf : Continuous F) : Continuous (signedLaw W F) :=
  (hf.mul h).div_const _

theorem EvenReading.normalized (h : EvenReading W) : EvenReading (Pressure.normalized W) :=
  fun _ => congrArg (· / mass W) (h _)

theorem EvenReading.signedLaw (h : EvenReading W) (hf : EvenReading F) :
    EvenReading (Pressure.signedLaw W F) :=
  fun _ => congrArg (· / mass W) (congrArg₂ (· * ·) (hf _) (h _))

theorem fourier_normalized (W : Reading V) (q : XY.Charge V) :
    fourier (normalized W) q = fourier W q / mass W := by
  simp only [fourier, normalized, ← mul_div_assoc, integral_div]

theorem fourier_signedLaw (W F : Reading V) (q : XY.Charge V) :
    fourier (signedLaw W F) q =
      (∫ z, F z * (XY.re (q z) * W z) ∂XY.product V) / mass W := by
  simp only [fourier, signedLaw, ← mul_div_assoc, integral_div,
    mul_left_comm (XY.re (q _))]

variable [DecidableEq V]

def pinLaw (S : Finset V) (W : Reading V) : Reading V :=
  fun z => W (fixAngles S 1 z) / pinned S W 1

def excessLaw (S : Finset V) (W : Reading V) : Reading V := pinLaw S W - normalized W

theorem continuous_pinLaw (S : Finset V) (h : Continuous W) : Continuous (pinLaw S W) :=
  (h.comp ((Twist.continuous_fixAngles S).comp (continuous_const.prodMk continuous_id))).div_const _

theorem continuous_excessLaw (S : Finset V) (h : Continuous W) : Continuous (excessLaw S W) :=
  (continuous_pinLaw S h).sub (continuous_normalized h)

theorem EvenReading.pinLaw (h : EvenReading W) (S : Finset V) :
    EvenReading (Pressure.pinLaw S W) := by
  intro z
  have he : fixAngles S 1 z⁻¹ = (fixAngles S 1 z)⁻¹ := by
    funext i
    by_cases hi : i ∈ S <;> simp [fixAngles, hi]
  rw [Pressure.pinLaw, Pressure.pinLaw, he, h _]

theorem EvenReading.excessLaw (h : EvenReading W) (S : Finset V) :
    EvenReading (Pressure.excessLaw S W) :=
  fun _ => congrArg₂ (· - ·) (h.pinLaw S _) (h.normalized _)

theorem Ferro.pinLaw_pos (h : Ferro W) (S : Finset V) (z : Angles V) : 0 < pinLaw S W z :=
  div_pos (h.pos _) (Twist.pinned_pos S h.continuous h.pos _)

theorem fourier_pinLaw {S : Finset V} (W : Reading V) (q : XY.Charge V)
    (hq : ∀ z, q (fixAngles S 1 z) = q z) :
    fourier (pinLaw S W) q = Ferro.peak W S q := by
  simp only [fourier, pinLaw, Ferro.peak, pinned, hq, ← mul_div_assoc, integral_div]

theorem fourier_excessLaw (S : Finset V) (h : Continuous W) (q : XY.Charge V) :
    fourier (excessLaw S W) q = fourier (pinLaw S W) q - fourier (normalized W) q := by
  have hi {A : Reading V} (ha : Continuous A) :
      Integrable (fun z => XY.re (q z) * A z) (XY.product V) :=
    ((XY.continuous_re.comp (map_continuous q)).mul ha).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [fourier, excessLaw, Pi.sub_apply, mul_sub]
  exact integral_sub (hi (continuous_pinLaw S h)) (hi (continuous_normalized h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
