module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Product

/-! Scale the outer pair back to its reference positions while moving
the small pair inward. The disconnected contribution has the same
homogeneity as the full four-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Critical Filter MeasureTheory
open Critical.Interaction hiding radius
open QFTInfra.Foundation Collision
open FirstZero.Ball (RealWord Separate integrate)
open scoped Topology ComplexConjugate

variable {P : FieldLaw 2} {H A : Dipole} {K : Kernel 2} {M : MomentFamily 2} {Δ : ℝ}
    {n : ℕ} {l : Fin n → Fin 2} {f : Fin n → RealTest}

open QFTInfra.CFT Stress Stress.Geometry
open FirstZero.Ball (reading)

open Stress.Insertion.Radial (Good)
variable {u v : Plane} {r : ℝ}

theorem Shell.separated (hs : Shell u v) (k : ℕ) :
    Function.Injective (Fin.append u (tick k • v)) := by
  have hv := hs.inner.good.shrink (tick_unit (k+1)).1 (tick_unit (k+1)).2
  rw [smul_smul,tick_succ] at hv
  have hh : Function.Injective (Fin.append (inverted (inverted u)) (tick k • v)) :=
    (hs.outer.good.word ![0,0]).joint_distinct (hv.word ![0,0])
  rwa [twice] at hh

theorem append_scale (u v : Plane) (hr : 0 < r) :
    (fun i => r • (Fin.append u (r⁻¹ • v) i) + (0 : Point 2)) =
      Fin.append (r • u) v := by
  funext i
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left,Fin.append_left,Pi.smul_apply,add_zero]
  | right i => rw [Fin.append_right,Fin.append_right,Pi.smul_apply,smul_inv_smul₀ hr.ne',add_zero]

theorem scale_four (hc : Conformal K Δ) (hr : 0 < r)
    (hi : Function.Injective (Fin.append u (r⁻¹ • v))) (i j : Fin 2) :
    four K (r • u) v i j = (r^(2*Δ))⁻¹ * ((r^(2*Δ))⁻¹ * four K u (r⁻¹ • v) i j) := by
  have he := (hc 4 (label i j) _ hi).1 1 0 r (by simp) hr
  simp only [Matrix.one_mulVec,append_scale _ _ hr,Nat.cast_ofNat] at he
  rw [show -(4:ℝ)*Δ = -(2*Δ) + -(2*Δ) by ring,Real.rpow_add hr,Real.rpow_neg hr.le,
    mul_assoc] at he
  exact he

theorem scale_connected (hc : Conformal K Δ) (hr : 0 < r)
    (hi : Function.Injective (Fin.append u (r⁻¹ • v))) :
    r^(2*Δ) * connected K Δ (r • u) v =
      (r⁻¹)^(2*Δ) * connected K Δ u (r⁻¹ • v) := by
  simp only [connected,scale_four hc hr hi,← Finset.mul_sum,chord_scale _ _ hr,
    chord_scale _ _ (inv_pos.mpr hr),Real.inv_rpow hr.le,inv_inv]
  have hp := Real.rpow_pos_of_pos hr (2*Δ)
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
