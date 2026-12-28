module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Smooth

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! A translation of reflected positions, pulled back by inversion.
The normalized primary factor is one at the origin of the path. -/

variable {n : ℕ} {p : Point 2} {x : Config 2 n}

def pole (p : Point 2) (i : Fin 3) (t : ℝ) : Point 2 := inversion p - t • axis i

def twist (x : Config 2 n) (i : Fin 3) (t : ℝ) : Config 2 n :=
  fun k => inversion (pole (x k) i t)

def factor (Δ : ℝ) (p : Point 2) (i : Fin 3) (t : ℝ) : ℝ :=
  radius (pole p i t) ^ (-(2*Δ)) / radius p ^ (2*Δ)

def multiplier (Δ : ℝ) (x : Config 2 n) (i : Fin 3) (t : ℝ) : ℝ :=
  ∏ k, factor Δ (x k) i t

@[simp] theorem pole_zero (p : Point 2) (i : Fin 3) : pole p i 0 = inversion p := by
  simp [pole]

@[simp] theorem twist_zero (x : Config 2 n) (i : Fin 3) : twist x i 0 = x := by
  funext k
  simp [twist, inv_twice]

theorem factor_zero (Δ : ℝ) (hp : p ≠ 0) (i : Fin 3) : factor Δ p i 0 = 1 := by
  have hr := radius_pos hp
  rw [factor, pole_zero, inv_radius hp, Real.inv_rpow hr.le, Real.rpow_neg hr.le,
    inv_inv, div_self (Real.rpow_pos_of_pos hr _).ne']

theorem multiplier_zero (Δ : ℝ) (hx : Good x) (i : Fin 3) :
    multiplier Δ x i 0 = 1 := by
  exact Finset.prod_eq_one fun k _ => factor_zero Δ (hx.2.1 k) i


theorem radius_partial (hp : p ≠ 0) (i : Fin 3) :
    fderiv ℝ radius p (axis i) = p i / radius p := by
  have he : fderiv ℝ (fun q : Point 2 => radius (q - 0)) p (axis i) =
      (p i - (0:Point 2) i) / radius (p - 0) := UniqueCFT.partial_radius_sub hp i
  simpa only [Pi.zero_apply, sub_zero] using he

theorem pole_deriv (p : Point 2) (i : Fin 3) : HasDerivAt (pole p i) (-(axis i)) 0 := by
  unfold pole
  simpa only [one_smul] using
    (((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_sub (inversion p))

theorem radius_pole_deriv (hp : p ≠ 0) (i : Fin 3) :
    HasDerivAt (fun t => radius (pole p i t)) (-p i / radius p) 0 := by
  have h : pole p i 0 ≠ 0 := by simpa only [pole_zero] using inv_ne hp
  have hd := ((radius_smooth h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    0 (pole_deriv p i)
  rw [map_neg, radius_partial h, pole_zero, inv_radius hp,
    show inversion p i = (radius p ^ 2)⁻¹ * p i from rfl] at hd
  have hn := (radius_pos hp).ne'
  convert hd using 1 <;> try rfl
  field_simp

theorem twist_deriv (hx : Good x) (i : Fin 3) :
    HasDerivAt (twist x i) (special x i) 0 := by
  refine hasDerivAt_pi.mpr fun k => ?_
  have hp := hx.2.1 k
  have hv : radius (pole (x k) i 0) ≠ 0 :=
    (radius_pos (by simpa only [pole_zero] using inv_ne hp)).ne'

  have hd := (((radius_pole_deriv hp i).pow 2).inv (pow_ne_zero 2 hv)).smul
    (pole_deriv (x k) i)
  simp only [Pi.inv_apply, Pi.pow_apply, pole_zero, inv_radius hp, Nat.cast_ofNat,
    Nat.reduceSub, pow_one] at hd
  have hn := (radius_pos hp).ne'
  convert hd using 1 <;> try rfl
  ext a
  simp only [special, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply,
    inversion, smul_eq_mul]
  field_simp
  ring

theorem factor_deriv (Δ : ℝ) (hp : p ≠ 0) (i : Fin 3) :
    HasDerivAt (factor Δ p i) (2 * Δ * p i) 0 := by
  have hr := radius_pos hp
  have hv : radius (pole p i 0) ≠ 0 := (radius_pos (by simpa only [pole_zero] using inv_ne hp)).ne'
  have hd := ((radius_pole_deriv hp i).rpow_const (p := -(2*Δ)) (Or.inl hv)).div_const
    (radius p ^ (2*Δ))
  rw [Real.rpow_sub_one hv, pole_zero, inv_radius hp, Real.inv_rpow hr.le,
    Real.rpow_neg hr.le, inv_inv] at hd
  have hn := (Real.rpow_pos_of_pos hr (2*Δ)).ne'
  convert hd using 1 <;> try rfl
  field_simp

theorem multiplier_deriv (Δ : ℝ) (hx : Good x) (i : Fin 3) :
    HasDerivAt (multiplier Δ x i) (specialCoefficient Δ x i) 0 := by
  have hd := HasDerivAt.finsetProd (u := Finset.univ)
    (fun k _ => factor_deriv Δ (hx.2.1 k) i)
  unfold multiplier specialCoefficient
  simpa only [Finset.prod_fn, factor_zero Δ (hx.2.1 _) i, Finset.prod_const_one,
    one_smul, ← Finset.mul_sum] using hd

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
