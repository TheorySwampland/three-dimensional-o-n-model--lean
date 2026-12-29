module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Dual

/-! The internal half-turn commutes with the pointwise
translation derivative. Thus the weakly lowered states retain
the same internal parity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open QFTInfra.CFT
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Insertion.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ p d t : ℝ} {i j : Fin 3}

variable (s : Field.Radial.System Q Δ) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    {x y : space Q Δ}

theorem half_state {n : ℕ} (l : Fin n → Fin 2) {z : Config 2 n} (hz : Good z) :
    action s ho halfTurn (state (magneticExtension (normalizedKernel Q)) Δ l z) =
      (-1:ℝ)^n • state (magneticExtension (normalizedKernel Q)) Δ l z := by
  rw [state,dite_eq_left hz]
  exact action_half s ho (hz.word l)

theorem half_derivative (i : Fin 3) (w : Word) :
    action s ho halfTurn (Word.P (magneticExtension (normalizedKernel Q)) Δ i w) =
      (-1:ℝ)^w.length • Word.P (magneticExtension (normalizedKernel Q)) Δ i w := by
  let L := (action s ho halfTurn).toContinuousLinearEquiv.toContinuousLinearMap
  have hd := step_state s.geometry.conformal w.label w.good i
  have ht : Tendsto (step w.point i) (𝓝 0) (𝓝 w.point) := by
    simpa using (step_deriv w.point i).continuousAt.tendsto
  refine (L.hasFDerivAt.comp_hasDerivAt 0 hd).unique
    ((hd.fun_const_smul ((-1:ℝ)^w.length)).congr_of_eventuallyEq ?_)
  filter_upwards [ht.eventually w.good.eventually] with t h
  exact half_state s ho w.label h

theorem lower_even (hx : action s ho halfTurn x = x) (h : Lowers i x y) :
    action s ho halfTurn y = y := by
  apply inner_vector_ext
  intro w
  have ha := (action s ho halfTurn).inner_map_map y
    (vector (magneticExtension (normalizedKernel Q)) Δ w)
  have hb := (action s ho halfTurn).inner_map_map x
    (Word.P (magneticExtension (normalizedKernel Q)) Δ i w)
  rw [action_half,real_inner_smul_right, h.vector w] at ha
  rw [hx,half_derivative,real_inner_smul_right] at hb
  rw [h.vector w]
  exact mul_left_cancel₀ (by positivity : (-1:ℝ)^w.length ≠ 0) (ha.trans hb.symm)

theorem odd_inner (hx : action s ho halfTurn x = x) (w : Word) (hw : Odd w.length) :
    ⟪x,vector (magneticExtension (normalizedKernel Q)) Δ w⟫ = 0 := by
  have hu := (action s ho halfTurn).inner_map_map x
    (vector (magneticExtension (normalizedKernel Q)) Δ w)
  rw [hx,action_half,hw.neg_one_pow,neg_one_smul,inner_neg_right] at hu
  exact neg_eq_self.mp hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical
end
