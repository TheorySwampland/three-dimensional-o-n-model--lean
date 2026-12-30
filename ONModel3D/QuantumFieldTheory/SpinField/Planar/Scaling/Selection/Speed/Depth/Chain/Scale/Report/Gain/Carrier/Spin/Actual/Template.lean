module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Channel
import Mathlib.Tactic.Linarith

/-! A lattice template with converging coefficients tracks the
corresponding centered, symmetric column at the wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter Finset MeasureTheory Critical Stress NonGaussian
open Equator.Rigid (normalizedLaw normalizedKernel axialUnit)
open Selection.Network.Height
open Selection.Network.Height.Window (readings synth_apply)
open Selection.Network.Eliminate (low sampleMesh)
open Selection.Network.Eliminate.Wall (column column_basis Test)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Shear.Positive (vacuum)
open Recursion.Hop (evenColumn evenColumn_apply)
open scoped Classical Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ p : ℝ} {S : LatticeFamily} {R c : Spacing}
    {i : ℕ → ℕ} {I : Type} [Fintype I] (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (s : Radial.System Q Δ) (e : OrthonormalBasis I ℝ (low Q Δ p))
    (F : I → readings (chamber 0 c))

local notation "v" => vacuum (normalizedKernel Q) Δ

theorem lowAt_support {n : ℕ} (hn : 1 ≤ n) (a : I → ℝ) :
    DependsOn (lowAt hν hS R e F n a) (box (2*n) : Set Site) := by
  let Z := column e (fun j => Window.inside hS (axialUnit hν) (sampleMesh R n) n (F j))
    (∑ j, a j • e j)
  have hs : DependsOn (fromWall (2*n) Z.val) (box (2*n) : Set Site) :=
    wall_support Z.property.1.1 (Z.property.2.mono (Finset.coe_subset.mpr (Cut.box_subset (by omega))))
      (by omega) le_rfl
  exact fun σ τ hστ => congrArg (· - _) (turnMean_support hs hστ)

theorem tracks_lowAt (hj : Joint Q) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    (hi : Tendsto i atTop atTop) (hR : R.val < 1/4096)
    (hl : Tendsto (fun n => law ν S (axialUnit hν) (sampleMesh R (i n))) atTop (𝓝 (normalizedLaw Q)))
    (hc : c.val ≤ R.val) {a : ℕ → I → ℝ} {x : low Q Δ p}
    (ha : Tendsto a atTop (𝓝 fun j => ⟪e j,x⟫)) :
    Tracks hν S s R i (fun n => lowAt hν hS R e F (i n) (a n))
      (evenColumn s ho v (wallMap s e hc F) x) := by
  let P (n : ℕ) (j : I) := Window.inside hS (axialUnit hν) (sampleMesh R (i n)) (i n) (F j)
  let X (n : ℕ) := column e (P n) (∑ j, a n j • e j)
  have h : Tracks hν S s R i (fun n => (X n).val) (wallMap s e hc F x) := by
    rw [wallMap,synth_apply]
    have ht := Tracks.sum fun j => (tracks_inner s hν hS hi hc (F j)).scale (tendsto_pi_nhds.mp ha j)
    refine ht.congr (fun n => (X n).property.1) (.of_forall fun n => ?_)
    funext σ
    unfold X
    simp only [map_sum,map_smul,column_basis,Submodule.coe_sum,Finset.sum_apply,
      Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
    rfl
  have h₁ := (h.wall (r := fun n => 2*i n) (fun _ => le_rfl)).mean hS hj ho
  rw [evenColumn_apply]
  exact h₁.center hS hj hi hR hl

theorem tracks_lowAt_basis (hj : Joint Q) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    (hi : Tendsto i atTop atTop) (hR : R.val < 1/4096)
    (hl : Tendsto (fun n => law ν S (axialUnit hν) (sampleMesh R (i n))) atTop (𝓝 (normalizedLaw Q)))
    (hc : c.val ≤ R.val) (j : I) :
    Tracks hν S s R i (fun n => lowAt hν hS R e F (i n) (Pi.single j 1))
      (evenColumn s ho v (wallMap s e hc F) (e j)) := by
  refine tracks_lowAt hν hS s e F hj ho hi hR hl hc ?_
  refine tendsto_const_nhds.congr fun _ => ?_
  funext k
  rw [e.inner_eq_ite]
  by_cases h : k = j
  · rw [h,ite_eq_left rfl,Pi.single_eq_same]
  · rw [ite_eq_right h,Pi.single_eq_of_ne h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
