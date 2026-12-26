module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Order
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Law
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Definition

/-! Logarithmic derivatives of the two split densities, with the endpoint
derivatives required by the integration by parts in centerstep/heat.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular

open Set
open Function (update update_eq_self)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D : ℝ} {d : V → ℝ}

def Sp (u v : E → V) (J t : E → ℝ) (d x : V → ℝ) (i : V) : ℝ :=
  slope u v J t x i - slope u v J 0 (d - x) i

def Sq (u v : E → V) (J t : E → ℝ) (d x : V → ℝ) (i : V) : ℝ :=
  slope u v J 0 x i - slope u v J t (d - x) i

theorem logSlope_pair (h : Network u v J D) (s t : E → ℝ) {f : (V → ℝ) → ℝ}
    (hf : ∀ x, f x = Z u v J s x * Z u v J t (d-x)) :
    Heat.LogSlope d (Split.density d f)
      (fun x i => slope u v J s x i - slope u v J t (d-x) i) where
  cont := (continuous_pi fun i => (continuous_slope h s i).sub
    ((continuous_slope h t i).comp (continuous_const.sub continuous_id))).continuousOn
  deriv x hx i := by
    have hy : 0 ≤ d - x := sub_nonneg.mpr hx.2
    have hp := (deriv_Z h s hx.1 i (show 0 ≤ x i from hx.1 i)).mono
      (Icc_subset_Ici_self (a := d i))
    have hq := (deriv_Z h t hy i (show 0 ≤ d i - x i from hy i)).comp (x i)
      (s := Icc 0 (d i)) ((hasDerivAt_id' _).const_sub (d i)).hasDerivWithinAt
      (fun _ hz => sub_nonneg.mpr hz.2)
    have he (r : ℝ) : update (d-x) i (d i - r) = d - update x i r := by
      rw [Function.update_sub, update_eq_self]
    have hd := (hp.fun_mul hq).div_const ((∏ j, d j) * Split.mass d f)
    simp only [Function.comp_apply, he, update_eq_self] at hd
    simp only [Split.density, hf]
    exact hd.congr_deriv (by ring)

theorem logSlope_plus (h : Network u v J D) (_hd : Split.Box d) (t : E → ℝ) :
    Heat.LogSlope d (Split.density d (Split.plus u v J t d)) (Sp u v J t d) := by
  refine logSlope_pair h t 0 fun x => ?_
  rw [Z_zero, Z, Split.plus, Split.base, mul_right_comm]

theorem logSlope_minus (h : Network u v J D) (_hd : Split.Box d) (t : E → ℝ) :
    Heat.LogSlope d (Split.density d (Split.minus u v J t d)) (Sq u v J t d) := by
  refine logSlope_pair h 0 t fun x => ?_
  rw [Z_zero, Z, Split.minus, Split.plus, Split.base, sub_sub_cancel]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular
end
