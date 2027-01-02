module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Open
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Angles
import Mathlib.Tactic.FunProp

/-! An explicit exterior curve implements the imaginary time action.
Only a neighbourhood of zero matters, so all sources in the curve
are admissible compact positive exponents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}
open QFTInfra.CFT (axis)
variable {i : Fin 3} {u : Point 2}
variable {σ b : ℝ} {R : Spacing}
open Cayley (transform Far)
open Evolution (Source)
open scoped Classical Matrix

def initial (d : Scalar.Law Q c Δ) (R : Spacing) (f : Test Q c) :=
  f.resize d.scales (one_div_pos.mpr R.property)

def clock (d : Scalar.Law Q c Δ) (R : Spacing) (f : Test Q c) (t : ℝ) : Test Q c :=
  if h : (transform d (initial d R f)).Good t then
    (transform d ((transform d (initial d R f)).turn d.tilts h)).resize d.scales R.property
  else f

theorem small_angle : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1+cos t := by
  exact ((continuous_const.add continuous_cos).tendsto (0:ℝ)).eventually_const_lt
    (by simp : (0:ℝ) < 1+cos 0)

theorem clock_maps (d : Scalar.Law Q c Δ) (R : Spacing) (f : Test Q c) :
    ∀ᶠ t in 𝓝 (0:ℝ), Maps Δ f (clock d R f t) (normalized 0 (-1) R.val (half t)) := by
  filter_upwards [small_angle,(transform d (initial d R f)).good] with t ht hh
  rw [clock,dite_eq_left hh]
  have he : Maps Δ f (initial d R f) (scale (1/R.val)) :=
    scaled d (one_div_pos.mpr R.property) f
  exact ((he.then_move (timed d hh)).then_move (scaled d R.property _)).replace
    fun z => by simp only [normalized,Function.comp_apply,time_cell ht]

theorem clock_far (d : Scalar.Law Q c Δ) (R : Spacing) (f : Source Q c) :
    ∀ᶠ t in 𝓝 (0:ℝ), Far (clock d R f.val t) :=
  tilted_margin R.property f.property (clock_maps d R f.val)

def path (d : Scalar.Law Q c Δ) (R : Spacing) (f : Source Q c) (t : ℝ) : Source Q c :=
  if h : Far (clock d R f.val t) then ⟨_,h⟩ else f

theorem path_maps (d : Scalar.Law Q c Δ) (R : Spacing) (f : Source Q c) :
    ∀ᶠ t in 𝓝 (0:ℝ), Maps Δ f.val (path d R f t).val (normalized 0 (-1) R.val (half t)) := by
  filter_upwards [clock_far d R f,clock_maps d R f.val] with t ht hh
  rw [path,dite_eq_left ht]
  exact hh

theorem path_zero (d : Scalar.Law Q c Δ) (R : Spacing) (f : Source Q c) :
    path d R f 0 = f := by
  refine Subtype.ext (((path_maps d R f).self_of_nhds.replace
    (B := id) ?_).unique (Maps.identity Δ f.val))
  intro z
  rw [half_zero,normalized_zero R.property]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
