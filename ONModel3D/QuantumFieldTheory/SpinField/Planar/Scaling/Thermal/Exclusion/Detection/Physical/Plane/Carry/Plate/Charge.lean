module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Plate.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Basic

/-! Test the full lattice shell against the common plane frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed (IsBoundedObservable)
open Wall.Separation.Patch.Analytic
open Wall.Separation.Patch.Analytic.Parallel.Experiment (Annular localAction coeff)
open Selection.Network.Eliminate.Origin.Cap
open Selection.Threshold (Fiber)
open Equator.Rigid.Special.Radial
open Equator.Rigid.Special.WallFilter (borel_sum borel_smul)
open Wall.Separation.Patch.Analytic.Parallel.Cubature (nodes cell)
open Stress.Fixed.Construction.Response (integrable_weight)
open Stress.Fixed.Shell.Slide (bounded_shift)
open scoped InnerProductSpace Classical Topology

namespace Flux

variable {U : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Forecast.Experiment U P H} {T : Fin 3 → ℕ → Probe} {s R L : ℝ}
    {f : Point 2 → ℝ}

theorem Session.shell_limit (h : Session E s R T) (hf : Annular s L f)
    (ht : ∀ᶠ i in U, ∀ j, IsBoundedObservable (T j i)) (z : H) :
    Tendsto (fun i => tested E R z i (localAction E.N 1 T E.X s f i)) U
      (𝓝 (Traction.Flux.charge (E.response R ![] ![] z) (fun _ => QFTInfra.CFT.axis 2) f)) := by
  have hi (j) : Integrable (fun y => coeff f j y * E.response R ![] ![] z y j 2) := by
    simpa only [mul_comm] using integrable_weight (hf.toWindow.continuous j)
      (hf.toWindow.bounded j) (fun y hy => h.continuous j z (shell_support hf j hy))
  have hd (y : Point 2) : Traction.Flux.density (E.response R ![] ![] z)
      (fun _ => QFTInfra.CFT.axis 2) f y = ∑ j, coeff f j y * E.response R ![] ![] z y j 2 := by
    unfold Traction.Flux.density
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single 2]
    · simp [coeff,QFTInfra.CFT.axis]
    · intro k _ hk
      simp only [QFTInfra.CFT.axis,Pi.single_eq_of_ne hk,mul_zero,zero_mul]
    · simp
  unfold Traction.Flux.charge
  simp_rw [hd]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  refine (tendsto_finsetSum Finset.univ (fun j _ => h.weighted_limit hf j z)).congr' ?_
  filter_upwards [ht,E.setup.priced] with i ht' hx
  let Z (j : Fin 3) (b : Site) := E.X i * QFTInfra.LatticeMaximalCorrelation.shift b (T j i)
  let c (j : Fin 3) (b : Site) := cell (E.N i) * (coeff f j (Parallel.scale (E.N i) b) * (1:ℝ)⁻¹^3)
  let D := nodes (s/2) (E.N i)
  have hz (j b) : IsBoundedObservable (Z j b) := hx.1.mul (bounded_shift (ht' j) b)
  have hb (j b) : IsBoundedObservable (c j b • Z j b) := (hz j b).smul _
  have ha (j) : IsBoundedObservable (∑ b ∈ D, c j b • Z j b) := .finsetSum _ (hb j) _
  dsimp only [tested,localAction,Parallel.Cubature.weighted]
  rw [borel_sum _ ha,sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [borel_sum _ (hb j),sum_inner]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [borel_smul (hz j b),real_inner_smul_left]
  simp only [c,inv_one,one_pow,mul_one,mul_assoc,Z]

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
