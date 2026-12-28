module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! The full two-point matrix for a variable-temperature limit.
Once the axial profile is an exact power, the second-order tests
on every pair of meshes agree automatically. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open Equator.Rigid (line components)
open Critical.Rotation (probes)

variable {S : LatticeFamily} {P Q : FieldLaw 2} {x y : Point 2} {η c C Δ : ℝ}

theorem pair (hS : IsRawField S) (hP : P ∈ family S) (i j : Fin 2) (hxy : x ≠ y) :
    Equator.Magnetic.kernel P 2 ![i,j] ![x,y] =
      if i = j then profile P (radius (x-y)) / 2 else 0 := by
  have hu := component P (Collision.radius_pos (sub_ne_zero.mpr hxy))
  rw [hu,mul_div_cancel_left₀ _ two_ne_zero,← radial hS hP hxy]
  have hi : Function.Injective (![x,y] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hxy
  obtain ⟨_,_,_,h⟩ := hP
  have he (k : ℕ) :
      FirstZero.Ball.RealWord P ![i,j] (probes ![x,y] k) =
        if i = j then FirstZero.Ball.RealWord P ![0,0] (probes ![x,y] k) else 0 := by
    have hv : probes ![x,y] k = ![probes ![x,y] k 0,probes ![x,y] k 1] := by
      funext l
      fin_cases l <;> rfl
    rw [hv]
    exact components (h.orthogonal hS) _ _ _ _
  by_cases hij : i = j
  · simp only [Equator.Magnetic.kernel,ite_eq_left hi,ite_eq_left hij]
    exact congrArg (limUnder atTop) (funext fun k => (he k).trans (ite_eq_left hij))
  simp only [Equator.Magnetic.kernel,ite_eq_left hi,ite_eq_right hij]
  apply Tendsto.limUnder_eq
  exact tendsto_const_nhds.congr fun k => ((he k).trans (ite_eq_right hij)).symm

theorem pair_eq (hS : IsRawField S) (hP : P ∈ family S) (hQ : Q ∈ family S)
    (he : ∀ r > (0:ℝ), profile P r = profile Q r)
    (l : Fin 2 → Fin 2) (x : Config 2 2) (hx : Function.Injective x) :
    Equator.Magnetic.kernel P 2 l x = Equator.Magnetic.kernel Q 2 l x := by
  have hl : l = ![l 0,l 1] := by funext i; fin_cases i <;> rfl
  have hy : x = ![x 0,x 1] := by funext i; fin_cases i <;> rfl
  have hn : x 0 ≠ x 1 := hx.ne (by decide)
  rw [hl,hy]
  erw [pair hS hP (l 0) (l 1) hn,pair hS hQ (l 0) (l 1) hn,
    he _ (Collision.radius_pos (sub_ne_zero.mpr hn))]

theorem profile_action (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hP : P ∈ family S) (hp : ∀ r > (0:ℝ), profile P r = r ^ (-2*Δ)) (s : ℝ) :
    ∀ r > (0:ℝ), profile P r = profile (action s P) r := by
  obtain ⟨_,_,_,h⟩ := hP
  intro r hr
  have ht := Real.exp_pos s
  have hv : 0 < profile P (Real.exp s) := by rw [hp _ ht]; positivity
  rw [action,flow,h.profile_zoom hS hg hη hc ht hv hr,hp r hr,hp _ ht,hp _ (mul_pos hr ht),
    Real.mul_rpow hr.le ht.le,mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos ht _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
