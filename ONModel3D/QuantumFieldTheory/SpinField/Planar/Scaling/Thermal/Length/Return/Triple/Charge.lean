module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Double

/-! The unnormalized crossed and mixed exchange bounds use only one
labelled move and stationarity. In particular the temperature may vary
with the pair of radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple

open Collision (State)
open NonGaussian Bridge.Arm StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Dipole (corr corr_inv corr_one)
open Bridge.Chain.Lattice
open Harmonic.Row (leg)

variable {ν : State}

private theorem upper (hν : Active ν) (P : XY.Charge Site) (u v x y : Site) :
    leg ν (P * evaluation u / evaluation v) x y * corr ν P ≤
      leg ν P u v * leg ν P x y + leg ν P u y * leg ν P x v := by
  let Q := P * evaluation u / evaluation v * evaluation x / evaluation y
  have he : Q / P = evaluation x * labels [u] / labels [y,v] := by
    simp only [Q,labels_cons,labels_nil,mul_one]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  have h := hν.corr_leg Q P x [u] [y,v] he
  rw [legSum_cons,legSum_cons,legSum_nil,add_zero,
    show Q * evaluation v / evaluation x = P * evaluation u / evaluation y by
      unfold Q
      apply Additive.ofMul.injective
      simp only [ofMul_div,ofMul_mul]
      abel] at h
  simp only [Q,div_mul_cancel, mul_div_cancel_right] at h
  exact h

private theorem vertex_double (hν : Active ν) (y x : Site) : vertex ν x x y = Charge.kernel ν (y-x) := by
  rw [vertex,← corr_inv,inv_div,← sq,← div_pow,← hν.integral_kernel y x]
  rfl

theorem crossed_upper (hν : Active ν) (y y' p r : Site) :
    crossed ν y y' p r ≤ twoPoint ν (y-p) * twoPoint ν (y'-r) + twoPoint ν (y-r) * twoPoint ν (y'-p) := by
  have h := upper hν 1 y p y' r
  simp only [Harmonic.Row.leg,one_mul,corr_one,mul_one,hν.corr_dipole] at h
  have e := leg_cross (ν := ν) y y' p r
  rw [Harmonic.Row.leg] at e
  rwa [e] at h

/-- Open one half of the double against the last two legs. -/
private theorem loaded_exchange (hν : Active ν) (y y' p q r : Site) :
    loaded ν y y' p q r * twoPoint ν (y-p) ≤
      vertex ν p q y * crossed ν y y' p r + vertex ν p r y * crossed ν y y' p q := by
  have h := upper hν (evaluation y / evaluation p) y q y' r
  rw [leg_open,leg_cross,leg_open,leg_cross,hν.corr_dipole,Harmonic.Row.leg] at h
  have e : evaluation y / evaluation p * evaluation y / evaluation q * evaluation y' / evaluation r =
      evaluation y^2 * evaluation y' / (evaluation p * evaluation q * evaluation r) := by
    apply word_eq
    simp only [ofMul_mul,ofMul_div,ofMul_pow]
    abel
  rwa [e] at h

theorem mixed_exchange (hν : Active ν) (y x a b : Site) :
    mixed ν y x a b * twoPoint ν (y-x) ≤
      Charge.kernel ν (y-x) * crossed ν y a x b + vertex ν x b y * vertex ν y a x := by
  have h := loaded_exchange hν y a x x b
  rw [vertex_double hν,crossed_meet] at h
  rwa [mixed,sq (evaluation x)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple
