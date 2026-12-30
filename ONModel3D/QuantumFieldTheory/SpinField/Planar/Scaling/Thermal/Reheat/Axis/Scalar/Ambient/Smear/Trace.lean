module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Smear.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Limit

/-! Identify the continuum level of each stress probe through joint strong convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Smear

open Critical Filter MeasureTheory QFTInfra.Foundation
open Critical.Rotation (probes probes_bump radius_pos radius_tendsto)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (position)
open Root (entry relative)
open Root.Gaussian (Design)
open Root.Gaussian.Work (move entry_move continuous_move)
open Root.Forecast (quadrature_tensor)
open Reheat.Integral (tests)
open Collision (cell rounded)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {n j : ℕ} {l : Fin n → Fin 2} {f : Fin n → RealTest} {y : Config 2 n} {x : Point 2}
    {u : ℕ → Site} {i t : Fin 3} {V : ℝ} {d : Design}

open Recovery.Strong.Mesh (field)
open Recovery.Plane.Transport (embed embedded tendsto_iff)
open Equator.Rigid.Special.Axis.Divergence.Field (vector vector_ae)
open Entry.Passage (mesh_law vector_limit)
open Stress.Shear.Net.Law.Limit (Stage)
open scoped OnePoint

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    (c : Surface.Realization ρ b Q π G (fun n => field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z Q)

open Entry (block column_limit)

include c hS h

theorem sample_limit {η k U : ℝ} (hg : Growth η k U) (hη : 0 < η) (hk : 0 < k) (hU : 0 < U)
    (d : Design) (j : ℕ) (i t : Fin 3) (l : Fin n → Fin 2) (f : Fin n → RealTest)
    (hu : Tendsto (fun k => position (a k) (u k)) atTop (𝓝 x)) :
    Tendsto (fun k => sample S (b k) (a k) (z k) l f
      (move (u k) (d.column (b k) (a k) (j+1) i t))) atTop
        (𝓝 ⟪block d Q (j+1) x i t,magnetic Q l f⟫_ℝ) := by
  have hl := (column_limit c hS h hg hη hk hU d j i t (x := x) (u := u) hu).inner (𝕜 := ℝ)
    (smooth_limit c hS h l f)
  rw [LinearIsometry.inner_map_map] at hl
  refine hl.congr fun k => ?_
  let W := d.column (b k) (a k) (j+1) i t
  have hW := d.column_continuous (b k) (a k) (j+1) i t
  have hV := continuous_move hW (u k)
  refine Eq.trans ?_ (sample_inner c hS h l f hV k)
  refine congrArg (fun X => ⟪X,_⟫_ℝ) ?_
  apply Lp.ext
  exact (embedded ((Surface.Plane.shift_preserves (b k) (u k)).comp (c.mesh k))
    (vector_ae (hW.memLp_of_hasCompactSupport (.of_compactSpace _)))).trans
      (embedded (c.mesh k) (vector_ae (hV.memLp_of_hasCompactSupport (.of_compactSpace _)))).symm

theorem smooth_level {η k U : ℝ} (hg : Growth η k U) (hη : 0 < η) (hk : 0 < k) (hU : 0 < U)
    (hV : d.Level S Q 1 one_pos (j+1) l (relative y x) i t V) :
    Tendsto (fun r => ⟪block d Q (j+1) x i t,magnetic Q l (probes y r)⟫_ℝ)
      atTop (𝓝 V) := by
  let u m := cell (a m) x
  have hu : Tendsto (fun m => position (a m) (u m)) atTop (𝓝 x) :=
    (Collision.tendsto_rounded x).comp (NonGaussian.Ratio.tendsto_atBot_of_vanishing h.fine)
  exact grid hS h hu hV fun r => sample_limit c hS h hg hη hk hU d j i t l _ hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Smear
end
