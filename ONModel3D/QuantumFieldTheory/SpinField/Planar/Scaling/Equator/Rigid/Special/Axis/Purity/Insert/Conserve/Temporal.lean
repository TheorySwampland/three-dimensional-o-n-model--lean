module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Discrete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Conserve.Vertical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Split off an equal amount of heat on both sides of the physical
field. The finite quotient in the Euclidean time direction then converges
to the real time derivative with the factor from Wick rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Recovery.Plane.Cone.Physical (translation)
open Equator.Rigid.Special.Radial (arrow plane_clock plane_commute plane_symm)
open Conserve (slope_pair)
open scoped ContDiff
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (X : Column g)

local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "κ" => (fun a : ℝ => time hν (nested_le U hW) g.tends ((a:ℂ)*Complex.I))
local notation "R" => Radial.travel (translation hν hW g.tends)
local notation "hR" => Radial.travel_shift (translation hν hW g.tends)

namespace Column

variable {a : ℝ}

def quotient (a : ℝ) (x y : H) (k : Fin 3) (e : ℝ) : ℂ :=
  (X.step*e)⁻¹ •
    (⟪κ a x,X.moved hW a e k (κ a y)⟫_ℂ - ⟪κ a x,X.base hW a e k (κ a y)⟫_ℂ)

def differential (a : ℝ) (x y : H) (k : Fin 3) : ℂ :=
  fderiv ℝ (Conserve.coefficient R ((germ hW X).op k (a+a) (a+a)) x y) 0 (arrow k)

theorem direction {x y : H} (ha : 0 < a) (hx : Conserve.Regular R x) (hy : Conserve.Regular R y) (k : Fin 3) :
    HasDerivAt (fun s : ℝ => phase k *
      ⟪R (-(s • arrow k)) (κ a x),X.value hW k a a (R (-(s • arrow k)) (κ a y))⟫_ℂ)
      (X.differential hW a x y k) 0 := by
  refine (Conserve.along hx hy ((germ hW X).op k (a+a) (a+a)) k).congr_of_eventuallyEq
    (.of_forall fun s => ?_)
  dsimp only [Conserve.coefficient]
  rw [germ_op,_root_.smul_apply,inner_smul_right,
    ← plane_commute hν hW g.tends a ha.le _ x,← plane_commute hν hW g.tends a ha.le _ y,
    plane_symm hν hW g.tends a ha,
    ← (X.value_heat hW k ha (add_pos ha ha) ha.le).1,
    ← (X.value_heat hW k ha ha ha.le).2]
  rfl

theorem temporal {x y : H} (ha : 0 < a) (hx : Conserve.Regular R x) (hy : Conserve.Regular R y) :
    Tendsto (X.quotient hW a x y 0) (𝓝[>] 0) (𝓝 (-Complex.I * X.differential hW a x y 0)) := by
  have hc := plane_clock hν hW g.tends
  have h : HasDerivAt (fun s : ℝ =>
      -⟪Radial.time R (-s) (κ a x),X.value hW 0 a a (Radial.time R (-s) (κ a y))⟫_ℂ)
      (X.differential hW a x y 0) 0 := by
    refine (X.direction hW ha hx hy 0).congr_of_eventuallyEq (.of_forall fun s => ?_)
    have he : -(s • arrow 0) = (-s,0) := by simp [arrow]
    dsimp only
    rw [he,phase,ite_eq_left rfl,neg_one_mul]
    rfl
  obtain ⟨du,dv,dz⟩ := Conserve.vertical hc hR ha h
  refine (slope_pair X.templates.size.1 (X.base_limit hW ha 0)
    du.differentiableAt dv.differentiableAt dz).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < a/128 by positivity)] with e he
  have hw := mul_pos X.templates.size.1 he.1
  have hl := mul_le_of_le_one_left he.1.le X.templates.size.2.1
  have ht : X.moved hW a e 0 * κ (X.step*e) = κ (X.step*e) * X.base hW a e 0 :=
    g.aligned_heat hW hw (show 0 < 5*e by linarith only [he.1]) (by linarith only [he.1,he.2])
      (X.clean 0 he.1 (by linarith only [he.1])) (X.moved_clean he.1 (by linarith only [he.1]) 0)
  have hs := Conserve.timed_pair hc (plane_symm hν hW g.tends) hw
    (show X.step*e < a by linarith only [hl,he.2,ha]) ht x y
  dsimp only [quotient]
  rw [add_zero,sub_zero,hs]

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
