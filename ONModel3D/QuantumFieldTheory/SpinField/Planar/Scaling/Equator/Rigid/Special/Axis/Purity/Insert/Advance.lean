module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Period
import Mathlib.Tactic.Linarith

/-! Moving the marks toward the ket by one period exchanges an identical
amount of heat from one side of the insertion to the other. The equality
already holds in each sufficiently fine row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (axialUnit normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open Selection.Network.Eliminate.Origin.Cap.Traction (slide)
open Planar.Stress (position)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}

private theorem period_heat {F G : Observable} (hF : IsBoundedObservable F)
    (hG : IsBoundedObservable G) {a n r : ℕ} (he : G = above F (2*n))
    (hD : DependsOn F (box r : Set Site)) (hD' : DependsOn G (box r : Set Site)) (ha : r ≤ a) :
    sandwich hν hG a a * step hν ^ n = step hν ^ n * sandwich hν hF a a := by
  rw [step_pow,← sandwich_right hν hG hD' ha ha,← sandwich_left hν hF hD ha ha]
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [sandwich_inner,sandwich_inner]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  have he' (τ : Config) : G τ = F (StatisticalMechanics.shift (lift (2*n)) τ) := congrFun he τ
  rw [he',shift_lift,show a+(a+2*n) = 2*n+a+a by omega,Nat.add_comm a (2*n)]

namespace Grid

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (g : Grid hν U t) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "κ" => (fun a : ℝ => time hν (nested_le U hW) g.tends ((a:ℂ)*Complex.I))

theorem aligned_heat {w L a : ℝ} {Z : Table} (hw : 0 < w) (hL : 0 < L) (ha : 16*L < a)
    (hZ : Z ∈ Clean (ball 0 L)) (hY : slide 0 w Z ∈ Clean (ball 0 L)) :
    g.op hW (g.aligned w) (slide 0 w Z) a a * κ w = κ w * g.op hW (g.aligned w) Z a a := by
  have hp := g.follows_aligned hw
  have hZ' := g.tame hp hL.le hZ ha ha
  have hY' := g.tame hp hL.le hY ha ha
  rw [op,op,← limit_heat hν hW g.tends hY' hw,← heat_limit hν hW g.tends hZ' hw]
  refine limit_eventually hν hW g.tends (hY'.mul (tame_step hν _)) ?_
  filter_upwards [g.inside hp hL.le hZ,g.inside hp hL.le hY,wall_below g.tends hL.le ha]
    with i hz hy hi
  exact period_heat (g.bounded _ _ i) (g.bounded _ _ i) (g.aligned_slide hw i 0 Z) hz hy (by omega)

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
