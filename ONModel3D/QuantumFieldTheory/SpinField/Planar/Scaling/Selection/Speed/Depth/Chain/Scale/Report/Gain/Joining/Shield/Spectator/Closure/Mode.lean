module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Frequency
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Projection
import Mathlib.Tactic.Ring

/-! A real sine acting on a magnetic wave gives the difference of two admissible waves. Their two arguments remain in the same exterior window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure

open Filter MeasureTheory Network Critical
open QFTInfra.Foundation (Point)
open Recovery.Strong.Magnetic (Window info record)
open Letter.Period.Magnetic.Initial (wave wave_le)
open scoped Classical Topology

variable {O : Set (Point 2)}

def dilate (f : Window O) (r : ℝ) : Window O :=
  ⟨r • f.val,f.property.1.smul_left (f := fun _ => r),
    (tsupport_smul_subset_right (fun _ => r) ⇑f.val).trans f.property.2⟩

def combine (g f : Window O) (r : ℝ) : Window O :=
  ⟨g.val + (dilate f r).val,g.property.1.add (dilate f r).property.1,
    (tsupport_add ⇑g.val ⇑(dilate f r).val).trans
      (Set.union_subset g.property.2 (dilate f r).property.2)⟩

def mode (f : Window O) (a : ℂ) (ω : Field 2) := wave a (ω f.val)

def blank (O : Set (Point 2)) : Window O :=
  ⟨0,HasCompactSupport.zero,by simp⟩

theorem blank_mode (O : Set (Point 2)) : mode (blank O) 1 = 1 := by
  funext ω
  simp [mode,blank,wave]

theorem sine (x y : ℝ) (a : ℂ) :
    Real.sin x * wave a y =
      (2:ℝ)⁻¹ * (wave (-Complex.I*a) (y+x) - wave (-Complex.I*a) (y-x)) := by
  simp only [wave, mul_comm Complex.I (Complex.ofReal _),Complex.mul_re,Complex.mul_im,
    Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,Real.cos_add,Real.cos_sub,Real.sin_add,Real.sin_sub]
  ring

theorem sine_mode (f g : Window O) (a : ℂ) (Z : Field 2 → ℝ) :
    (fun ω => Real.sin (ω f.val)) * Z * mode g a =
      (2:ℝ)⁻¹ • (Z * mode (combine g f 1) (-Complex.I*a) -
        Z * mode (combine g f (-1)) (-Complex.I*a)) := by
  funext ω
  simp only [Pi.mul_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mode,combine,dilate,
    map_add,map_smul,one_mul,neg_one_mul]
  rw [mul_comm (Real.sin _),mul_assoc,sine]
  simp only [sub_eq_add_neg]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure
end
