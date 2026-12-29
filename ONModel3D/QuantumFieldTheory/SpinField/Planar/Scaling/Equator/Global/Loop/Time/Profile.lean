module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Gradient

/-! Equal-radius readings averaged over the power law of the opening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Filter MeasureTheory Real Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open scoped Topology
open StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open Potential.Power (law support probability)

def profile (S : Finset Sweep.Site → ℝ) (p : ℝ) (w : ℝ × ℝ) :=
  mix p (fun b => Radial.mean S b w.1 w.1) w.2

def driver (S : Finset Sweep.Site → ℝ) (p x t : ℝ) :=
  mix p (fun b => flux S b t) x

def angleRate (S : Finset Sweep.Site → ℝ) (p : ℝ) (w : ℝ × ℝ) :=
  p * (Radial.mean S (exp w.2) w.1 w.1 - profile S p w)

def potential (S : Finset Sweep.Site → ℝ) (α p : ℝ) :=
  average α (profile S p)

theorem time_aperture {B x z : ℝ} (hx : exp x ≤ B) (hz : z ∈ Ioc (0 : ℝ) 1) :
    exp x * z ∈ Ioc 0 B :=
  ⟨mul_pos (exp_pos x) hz.1, (mul_le_of_le_one_right (exp_pos x).le hz.2).trans hx⟩

variable {p : ℝ} {S : Finset Sweep.Site → ℝ} {M : ℝ}

theorem mean_slice (hs : StripEntropy S M) (t : ℝ) :
    Measurable fun b => Radial.mean S b t t :=
  (Radial.mean_measurable hs).comp
    (show Measurable (fun b : ℝ => ((t,t),b)) by fun_prop)

theorem mean_time (hs : StripEntropy S M) (b : ℝ) :
    Measurable fun t => Radial.mean S b t t :=
  (Radial.mean_measurable hs).comp
    (show Measurable (fun t : ℝ => ((t,t),b)) by fun_prop)

theorem profile_measurable (hs : StripEntropy S M) (hp : 0 < p) (x : ℝ) :
    Measurable fun t => profile S p (t,x) := by
  let _ := probability hp
  have hm : Measurable (fun v : ℝ × ℝ => Radial.mean S (exp x * v.2) v.1 v.1) :=
    (Radial.mean_measurable hs).comp
      (show Measurable (fun v : ℝ × ℝ => ((v.1,v.1),exp x * v.2)) by fun_prop)
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem angle_measurable (hs : StripEntropy S M) (hp : 0 < p) (x : ℝ) :
    Measurable fun t => angleRate S p (t,x) :=
  ((mean_time hs (exp x)).sub (profile_measurable hs hp x)).const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
end
