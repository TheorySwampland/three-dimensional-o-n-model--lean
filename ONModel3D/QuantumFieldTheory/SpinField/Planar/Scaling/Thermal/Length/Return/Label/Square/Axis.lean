module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Mirror.Square
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Reading

/-! Axis and translation comparisons for the ordinary and double
insertions in a free state at the temperature of the chosen row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.Bridge NonGaussian.Dipole
open NonGaussian.Dipole.Label (Far)
open NonGaussian.Threshold (axial)
open Collision (State)

variable {ν : State} {r : ℕ} {x y : Site}

theorem magnetic (hν : Active ν) (h : Far r x y) :
    twoPoint ν (x-y) ≤ axial ν r :=
  hν.magnetic_order.le_axis (by rw [← dist_eq_norm]; exact h)

theorem charge (hν : Active ν) (h : Far r x y) :
    Charge.kernel ν (x-y) ≤ Charge.axial ν r :=
  hν.kernel_order.le_axis (by rw [← dist_eq_norm]; exact h)

theorem center (hν : Active ν) (x u v : Site) :
    fourPoint ν x x u v = fourPoint ν 0 0 (u-x) (v-x) := by
  let f (σ : SpinConfiguration 2) :=
    XY.re (XY.point (σ 0) * XY.point (σ 0) / (XY.point (σ (u-x)) * XY.point (σ (v-x))))
  have hf : Continuous f := by unfold f; apply XY.continuous_re.comp; fun_prop
  have h := integral_translate x ν hf
  rw [(translationInvariant_iff _).mp hν.regular.reflection.stationary x] at h
  simpa only [fourPoint, f, shift, add_zero, add_sub_cancel] using h.symm

theorem origin_triangle (hν : Active ν) (p q b : Site) :
    fourPoint ν 0 0 p q * twoPoint ν b ≤
      fourPoint ν 0 0 p b * twoPoint ν q + fourPoint ν 0 0 q b * twoPoint ν p := by
  obtain ⟨β,hb,rfl⟩ := hν
  exact Arm.origin_triangle hb.1.le p q b

theorem point_upper (hν : Active ν) (p q x y : Site) :
    fourPoint ν p q x y ≤
      twoPoint ν (x-p) * twoPoint ν (y-q) + twoPoint ν (y-p) * twoPoint ν (x-q) := by
  obtain ⟨β,hb,rfl⟩ := hν
  exact sub_nonneg.mp (deficit_nonneg hb.1.le p q x y)

open NonGaussian.Dipole.Reflection (single)

theorem pair_four (ν : State) (p q x y : Site) :
    realPair ν (single p * single q) (single x * single y) = fourPoint ν p q x y := by
  apply integral_congr_ae
  filter_upwards with σ
  simp only [Pi.mul_apply, single, XY.re, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]

theorem pair_local (p q : Site) (σ τ : SpinConfiguration 2) (h : Set.EqOn σ τ {p,q}) :
    (single p * single q) σ = (single p * single q) τ := by
  simp only [Pi.mul_apply, single, h (show p ∈ ({p,q} : Set Site) by simp),
    h (show q ∈ ({p,q} : Set Site) by simp)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label
