module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Update
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Interior
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Rotor

/-!
# Current tests on an arbitrary finite set of bonds
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics PhaseDiagram
open scoped InnerProductSpace

variable {Λ Ω : Finset Site} {S : Finset LatticeBond} {d : LatticeBond → ℝ} {C : ℝ}

def probe (S : Finset LatticeBond) (d : LatticeBond → ℝ) : Observable :=
  fun σ => ∑ e ∈ S, d e * Current.bond betaChi e.2 e.1 σ

def charge (σ : SpinConfiguration 2) (e : LatticeBond) : Circle :=
  XY.point (σ e.1) / XY.point (σ (target e))

def ratio (S : Finset LatticeBond) (d : LatticeBond → ℝ) (t : ℝ) : Observable :=
  fun σ => Real.exp (∑ e ∈ S, betaChi * (XY.re (charge σ e * Circle.exp (t * d e)) -
    XY.re (charge σ e)))

theorem continuous_probe (S : Finset LatticeBond) (d : LatticeBond → ℝ) :
    Continuous (probe S d) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul Stiffness.Generator.continuous_current

theorem continuous_charge (e : LatticeBond) : Continuous (fun σ => charge σ e) :=
  (XY.point.continuous.comp (continuous_apply e.1)).div'
    (XY.point.continuous.comp (continuous_apply (target e)))

theorem continuous_ratio (S : Finset LatticeBond) (d : LatticeBond → ℝ) (t : ℝ) :
    Continuous (ratio S d t) :=
  (continuous_finsetSum _ fun e _ => continuous_const.mul
    ((XY.continuous_re.comp ((continuous_charge e).mul continuous_const)).sub
      (XY.continuous_re.comp (continuous_charge e)))).rexp

theorem charge_fill (Λ : Finset Site) (e : ↥(incidentBonds Λ)) (σ : SpinConfiguration 2)
    (η : Pattern 2 Λ) :
    charge (fillRegion Λ σ η) e.val =
      XY.bondCharge Λ e (XY.points ↥Λ η) * XY.bondPhase Λ σ e := by
  rw [charge, XY.point_fill, XY.point_fill, mul_div_mul_comm]
  rfl

theorem bond_im (σ : SpinConfiguration 2) (e : LatticeBond) :
    Current.bond betaChi e.2 e.1 σ = betaChi * -XY.im (charge σ e) := by
  have he (a b : Spin 2) : XY.im (XY.point a / XY.point b) =
      XY.im (XY.point a) * XY.re (XY.point b) - XY.re (XY.point a) * XY.im (XY.point b) := by
    simp [XY.im, XY.re, div_eq_mul_inv, Complex.mul_im, sub_eq_add_neg]
    ring
  rw [Current.bond, Stiffness.current, generator_eq, Stiffness.Generator.basicRotation_apply,
    inner_sub_left, real_inner_smul_left, real_inner_smul_left, charge, he]
  simp only [Stiffness.Generator.axis, EuclideanSpace.inner_single_left, map_one, one_mul,
    FixedCenter.Large.Plane.re_point, FixedCenter.Large.Plane.im_point, target]
  ring

def bonds (r : ℕ) (i : Fin 3) : Finset LatticeBond :=
  (box (2*r)).image (fun x => (x, i))

def direction (r : ℕ) (i : Fin 3) : LatticeBond → ℝ := fun e => coeff r i e.1

theorem J_eq (r : ℕ) (i : Fin 3) : J r i = probe (bonds r i) (direction r i) := by
  funext σ
  rw [probe, bonds, Finset.sum_image (by
    intro x _ y _ h
    exact congrArg Prod.fst h)]
  rfl

theorem bonds_incident (r : ℕ) (i : Fin 3) :
    bonds r i ⊆ incidentBonds (box (6*r-1)) := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
  exact mem_incident.mpr (.inl (Critical.Cut.box_subset (by omega : 2*r ≤ 6*r-1) hx))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
