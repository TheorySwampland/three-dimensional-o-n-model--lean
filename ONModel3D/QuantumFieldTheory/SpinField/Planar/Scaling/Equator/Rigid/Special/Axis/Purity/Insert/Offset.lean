module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Displacement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Linear
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Operator

/-! A whole-plane displacement moves both boundary vectors and the insertion
by the same amount. The displacements used for the two spatial arrows agree
exactly with the periods of the chosen grid. -/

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
open Recovery.Plane.Cone (spatial_ae)
open Recovery.Plane.Cone.Position (transport offset halfSteps)
open Thermal.Bond (shift_preserves)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

private theorem commute_shifts (b c : Site) (σ : Config) :
    StatisticalMechanics.shift b (StatisticalMechanics.shift c σ) =
      StatisticalMechanics.shift c (StatisticalMechanics.shift b σ) := by
  funext x
  change σ (c + (b+x)) = σ (b + (c+x))
  rw [add_left_comm]

theorem transport_pair {F G : Observable} (hF : IsBoundedObservable F) (hG : IsBoundedObservable G)
    (d : UniqueCFT.Entropy.Sweep.Site) (he : G = F ∘ StatisticalMechanics.shift (Equator.Plane.place d))
    (a b : ℕ) (x y : Whole ν) :
    ⟪transport hν d x,sandwich hν hG a b (transport hν d y)⟫_ℂ =
      ⟪x,sandwich hν hF a b y⟫_ℂ := by
  have hd := shift_preserves hν (Equator.Plane.place d)
  have ht := shift_preserves hν (lift (a+b))
  have h := pull hd (sandwich_integrable hν hF a b x y).aestronglyMeasurable
  rw [sandwich_inner,sandwich_inner,h]
  refine integral_congr_ae ?_
  filter_upwards [spatial_ae hν _ (Equator.Plane.Bridge.place_zero d) x,
    ht.quasiMeasurePreserving.ae_eq_comp (spatial_ae hν _ (Equator.Plane.Bridge.place_zero d) y)] with σ hx hy
  dsimp only [Function.comp_apply] at hx hy ⊢
  rw [transport,hx,hy,he,Function.comp_apply,
    commute_shifts (Equator.Plane.place d) (lift a),
    commute_shifts (Equator.Plane.place d) (lift (a+b))]

theorem advance_plane {w : ℝ} (hw : 0 < w) (t : ℕ → ℝ) (i : ℕ) {k : Fin 3} (hk : k ≠ 0) :
    Equator.Plane.place (offset t (w • (Radial.arrow k).2) i) = Grid.advance t w i k := by
  have h₀ : 0 ≤ w * Real.exp (t i) / 2 := by positivity
  have hc : ⌊w * Real.exp (t i) / 2⌋ = (count t w i : ℤ) := by
    change _ = (⌊Real.exp (t i)/2 * w⌋₊ : ℤ)
    rw [show Real.exp (t i)/2 * w = w * Real.exp (t i)/2 by ring,Int.natCast_floor_eq_floor h₀]
  funext j
  fin_cases k
  · exact (hk rfl).elim
  all_goals
    fin_cases j <;> simp [Equator.Plane.place,offset,halfSteps,Radial.arrow,
      h₀,hc,Grid.advance,two_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
