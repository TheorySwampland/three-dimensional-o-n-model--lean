module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.ChangeProduct

/-! The error in splitting a pair of formal tests under one posterior
is a finite convolution of the original conditional covariances in
each degree. Both arguments may have positive-degree terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Reading.Orbit.Insertion
open Meet.Reading.Orbit.Insertion.Variation (covariance)
open Meet.Restart.Layer (shiftMap)
open Letter.Packet.Field
open Letter.Period (covarianceLinear_apply covarianceSeries covarianceSeries_term)
open Letter.Period.Mark.Shift (piece expansion)
open Module MvPowerSeries Finset
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "T" => s.dynamics.T s.dynamics.potential

def splitError (F G : Test) (u : Site) : Test :=
  posterior s (blend F (linear (S u) G)) -
    blend (posterior s F) (posterior s (linear (S u) G))

private theorem split_embed (f g : regular v.fixed) (u : Site) (d : Fin r →₀ ℕ) :
    term d (splitError s (embed f) (embed g) u) = covariance T f (S u g) d := by
  rw [splitError,linear_embed,blend_embed,linear_embed,
    map_sub,posterior,lift_embed,blend_term]
  simp only [lift_embed,covariance,convolve]
  change T d (times (S u g) f) - _ = T d (times f (S u g)) - _
  rw [times_comm]

def multiplySeries (F : Test) : Module.End R Test :=
  operate (generator fun d => term d F)

theorem multiplySeries_apply (F G : Test) :
    multiplySeries F G = blend F G := rfl

private theorem split_one (f : regular v.fixed) (u : Site) (G : Test) :
    splitError s (embed f) G u = covarianceSeries T v.homogeneous f u G := by
  let Q := (posterior s).comp ((multiplySeries (embed f)).comp (linear (S u))) -
    (multiplySeries (posterior s (embed f))).comp ((posterior s).comp (linear (S u)))
  have he : Q = covarianceSeries T v.homogeneous f u := by
    apply lift_ext
    intro g
    apply Series.ext
    intro d
    change term d (splitError s (embed f) (embed g) u) = _
    rw [split_embed,covarianceSeries,lift_embed,LinearMap.comp_apply,covarianceLinear_apply]
  exact DFunLike.congr_fun he G

private def defect (G : Test) (u : Site) : Module.End R Test :=
  (posterior s).comp (multiplySeries (linear (S u) G)) -
    (multiplySeries (posterior s (linear (S u) G))).comp (posterior s)

private theorem defect_apply (F G : Test) (u : Site) : defect s G u F = splitError s F G u := by
  simp only [defect,LinearMap.sub_apply,LinearMap.comp_apply,multiplySeries_apply,splitError]
  rw [blend_comm _ F,blend_comm _ (posterior s F)]

theorem split_term (F G : Test) (u : Site) (d : Fin r →₀ ℕ) :
    term d (splitError s F G u) =
      ∑ a ∈ antidiagonal d, ∑ b ∈ antidiagonal a.1,
        covariance T (term a.2 F) (S u (term b.1 G)) b.2 := by
  rw [← defect_apply,Letter.Period.Mark.Shift.expansion]
  refine sum_congr rfl fun a _ => ?_
  change term a.1 (defect s G u (embed (term a.2 F))) = _
  rw [defect_apply,split_one,covarianceSeries_term]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
