module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Before reconstruction, the sign of one color kills the mixed entry
and exchanging colors leaves the normalized diagonal unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Tower

open Critical.Interaction (Kernel Conformal UnitTwoPoint)
open QFTInfra.Foundation (Config)
open Recovery.Letter.Restart.Symmetry (Signed)

variable {K : Kernel 2} {δ : ℝ}

theorem entries (h : Spherical.Moment.Signed K) (i j : Fin 2) (x : Config 2 2) :
    K 2 ![i,j] x = if i = j then K 2 ![0,0] x else 0 := by
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl]
    have ha := h 2 ⟨Equiv.swap i 0,fun _ => false⟩ ![i,i] x
    have hb : (Equiv.swap i 0) ∘ ![i,i] = ![0,0] := by
      funext r
      fin_cases r <;> simp
    erw [hb] at ha
    simpa only [Signed.sign,Bool.false_eq_true,ite_false,Finset.prod_const_one,
      one_mul] using! ha
  rw [ite_eq_right he]
  have ha := h 2 ⟨Equiv.refl _,fun a => decide (a = i)⟩ ![i,j] x
  have hb : (Equiv.refl (Fin 2)) ∘ ![i,j] = ![i,j] := rfl
  norm_num [Fin.prod_univ_two,Signed.sign,hb,Ne.symm he] at ha
  have h₀ : K 2 ![i,j] x = -K 2 ![i,j] x := ha
  linarith only [h₀]

theorem normalized (h : Conformal K δ) (ho : Spherical.Moment.Signed K)
    (ha : K 2 ![0,0] ![0,Pi.single 0 1] = 1) : UnitTwoPoint K δ := by
  intro i j x y hxy
  rw [entries ho i j, Thermal.Crossing.pair_of_axis h ha hxy]
  rfl

end Coupling.Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
