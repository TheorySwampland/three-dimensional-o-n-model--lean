module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Charge

/-! The real site readings are unchanged by reversing every charge or
permuting either word. Their two-leg entry is the rescaled lattice edge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open NonGaussian
open NonGaussian.Bridge.Arm (labels readCharge_inv readCharge_one labels_nil)
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Collision.Ring (spinUnit_pos link)

variable {ν : State}

theorem site_nonneg (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ) (P N : List Site) :
    0 ≤ site ν z n P N :=
  mul_nonneg (pow_nonneg (spinUnit_pos z n).le _) (siteMoment_nonneg hν P N)

theorem site_comm (ν : State) (z : UnitFn) (n : ℕ) (P N : List Site) :
    site ν z n P N = site ν z n N P := by
  rw [site, site, add_comm P.length, siteMoment_re, siteMoment_re,
    ← readCharge_inv ν (labels P / labels N), inv_div]

theorem site_perm (ν : State) (z : UnitFn) (n : ℕ) {P N P' N' : List Site}
    (hp : P.Perm P') (hn : N.Perm N') : site ν z n P N = site ν z n P' N' := by
  have he (a b : List Site) (h : a.Perm b) : labels a = labels b :=
    (h.map evaluation).prod_eq
  rw [site, site, hp.length_eq, hn.length_eq, siteMoment_re, siteMoment_re,
    he P P' hp, he N N' hn]

@[simp] theorem site_nil (ν : State) (z : UnitFn) (n : ℕ) : site ν z n [] [] = 1 := by
  simp only [site, List.length_nil, Nat.zero_add, pow_zero, one_mul, siteMoment_re, labels_nil,
    div_one, readCharge_one]

theorem site_unbalanced (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    {P N : List Site} (hne : P.length ≠ N.length) : site ν z n P N = 0 := by
  rw [site, siteMoment_unbalanced hν hne, Complex.zero_re, mul_zero]

theorem site_pair (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ) (i j : Site) :
    site ν z n [i] [j] = link ν z n i j := by
  rw [site, siteMoment_singleton hν, Complex.ofReal_re]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
