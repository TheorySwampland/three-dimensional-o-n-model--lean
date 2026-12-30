module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Reindex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Translate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window.Scaled
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! See the fine lattice from one cell of a block. Its center and width
are exact in sample units. The change of field normalization tends to
the one dictated by the scaling dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter MeasureTheory Critical Stress NonGaussian
open Equator.Rigid (normalizedLaw axialUnit Measured)
open Recovery.Plane (Realization)
open Recovery.Plane.Embedding (translate_field)
open Recovery.Strong.Mesh (field)
open Selection.Network.Height
open Selection.Network.Eliminate (sampleMesh sampleMesh_val vanishing)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Thermal.Bond.Single (reciprocalScale)
open Recursion.Hop (spot cell)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

theorem sample_cell (R : Spacing) (m : ℕ) {n : ℕ} (hn : 0 < n) :
    sampleMesh R n = Dilation.mesh (reciprocalScale (Recursion.Hop.cell m)) (sampleMesh R (width m*n)) := by
  have hw : (0:ℝ) < width m := Nat.cast_pos.mpr (width_pos m)
  refine Subtype.ext ?_
  change (sampleMesh R n).val = ((width m:ℝ)⁻¹)⁻¹ * (sampleMesh R (width m*n)).val
  rw [sampleMesh_val R hn,sampleMesh_val R (Nat.mul_pos (width_pos m) hn),Nat.cast_mul,inv_inv]
  field_simp

theorem location_cell (R : Spacing) (m : ℕ) {n : ℕ} (hn : 0 < n) (e : Site) :
    Recovery.location (sampleMesh R (width m*n)) (n • e) = R.val • spot m e := by
  have hw : (0:ℝ) < width m := Nat.cast_pos.mpr (width_pos m)
  funext j
  change (sampleMesh R (width m*n)).val * (((n • e) j : ℤ) : ℝ) =
    R.val * ((width m:ℝ)⁻¹*(e j:ℝ))
  rw [sampleMesh_val R (Nat.mul_pos (width_pos m) hn),Nat.cast_mul,Pi.smul_apply,nsmul_eq_mul,
    Int.cast_mul,Int.cast_natCast]
  field_simp

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ} {p : RealTest}
    {S : LatticeFamily} {R : Spacing} {i : ℕ → ℕ} {m : ℕ}

theorem cell_realization (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (s : Radial.System Q Δ)
    (hi : Tendsto i atTop atTop) (hi₀ : ∀ n, 0 < i n)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (sampleMesh R (width m*i n))) atTop (𝓝 Q))
    (e : Site) {Ξ : Type} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    (q : Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun n => field S (axialUnit hν) (sampleMesh R (width m*i n)))) :
    Realization ρ ν.toMeasure (normalizedLaw Q) (fun n => θ (i n • e) ∘ π n)
      (affine Δ (R.val • spot m e) (Recursion.Hop.cell m) ∘ G) (fun n => field S (axialUnit hν) (sampleMesh R (i n))) := by
  let a (n) := sampleMesh R (width m*i n)
  let r := Recursion.Hop.cell m
  let t := reciprocalScale r
  let x := R.val • spot m e
  have ha : Vanishing a := (Selection.Network.Eliminate.vanishing R).comp (tendsto_atTop_mono
    (fun n => Nat.le_mul_of_pos_left (i n) (width_pos m)) hi)
  have hu := Window.unit_limit hν hS hp hw hQ s ha hl t
  refine ⟨fun n => (Thermal.Bond.shift_preserves hν (i n • e)).comp (q.mesh n),
    (preserving s x r).comp q.field,fun n => (lattice_scaled hS _ _).1,fun f => ?_⟩
  let g := SchwartzMap.compSubConstCLM ℝ x (Dilation.pull t f)
  have h := Window.in_measure (fun n => (continuous_eval_const g).measurable.comp
    ((q.measurable n).comp (q.mesh n).measurable)) (q.limit g) hu (r.val^(Δ-3))
  refine h.congr_left fun n => .of_forall fun ξ => ?_
  have he : reciprocalScale t = r := Subtype.ext (inv_inv _)
  simp only [Function.comp_apply]
  rw [sample_cell R m (hi₀ n),Window.field_mesh hS _ Δ,translate_field hS,
    location_cell R m (hi₀ n)]
  change _ = _ * Thermal.Bond.Single.field Δ (reciprocalScale t) _ _
  rw [he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
