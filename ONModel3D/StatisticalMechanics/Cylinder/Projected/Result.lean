module

public import ONModel3D.StatisticalMechanics.Cylinder.Projected.Heat
import Mathlib.Tactic

/-! Exact heat sums on internal multiplicity spaces with an optional
momentum selector. At even width the full time is any integral aspect
ratio times the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Projected

variable {N d L : ℕ+} {β b : ℝ} {R : Action N d} {m r : ℕ}

theorem heat (hβ : 0 ≤ β) (hv : IsVacuumValue N L β b) (hR : IsType R) (hm : 0 < m)
    (p : Option Momentum) :
    HasSum (fun E : ℝ => (((Module.finrank ℂ (copies β b L R p {E}) : ℝ) *
        Real.exp (-((2*m:ℕ) : ℝ) * E) : ℝ) : ℂ))
      (Energy.extract p (F (L := L) β b R m)) := by
  let f (E : ℝ) (y : Square L) :=
    (Real.exp (-((2*m:ℕ) : ℝ) * E) : ℂ) * component β b R E y
  have h := Energy.extract_sum p (f := f) (g := F β b R m) (component_sum hβ hv hR hm)
  refine h.congr_fun fun E => ?_
  unfold f
  rw [Energy.extract_mul,extract_component hv.1 hR,Complex.ofReal_mul,
    Complex.ofReal_natCast,mul_comm]

theorem result (hβ : 0 ≤ β) (hv : IsVacuumValue N L β b) (heven : Even L.val)
    (hR : IsType R) (hr : 0 < r) (p : Option Momentum) :
    HasSum (fun E : ℝ => (((Module.finrank ℂ (copies β b L R p {E}) : ℝ) *
        Real.exp (-(r : ℝ) * L.val * E) : ℝ) : ℂ))
      (Energy.extract p (F (L := L) β b R (r * L.val / 2))) := by
  have hdiv : 2 * (r * L.val / 2) = r * L.val :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right heven.two_dvd r)
  have hpos : 0 < r * L.val := mul_pos hr L.property
  have hm : 0 < r * L.val / 2 := by omega
  have h := heat hβ hv hR hm p
  simpa only [hdiv,Nat.cast_mul,neg_mul] using h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Projected
end
