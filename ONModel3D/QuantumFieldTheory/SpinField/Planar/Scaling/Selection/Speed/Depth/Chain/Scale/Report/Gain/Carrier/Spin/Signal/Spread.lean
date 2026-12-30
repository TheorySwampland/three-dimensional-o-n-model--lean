module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Place
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window.Scaled
import Mathlib.Tactic.Positivity

/-! Distribute one template over the full block. All offsets give the
same reading against a primary mode, so the spatial average costs
only the radial factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Filter Finset MeasureTheory Critical Stress NonGaussian
open Equator.Rigid (normalizedLaw normalizedKernel axialUnit)
open Selection.Network.Height
open Selection.Network.Height.Window (readings synth_basis)
open Selection.Network.Eliminate (low sampleMesh sampleMesh_val)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber)
open Selection.Letter.Packet.Field.Annulus.Symmetry (average average_apply)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Shear.Positive (vacuum)
open Recursion.Hop (evenColumn evenColumn_apply)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ p : ℝ} {S : LatticeFamily} {R c : Spacing}
    {i : ℕ → ℕ} {I : Type} [Fintype I] (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (s : Radial.System Q Δ) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    (e : OrthonormalBasis I ℝ (low Q Δ p)) (F : I → readings (chamber 0 c))

local notation "v₀" => vacuum (normalizedKernel Q) Δ

open Critical.Interaction (radius)
open Thermal.Bond.Single (reciprocalScale)
open Annulus (Local move move_zero)
open Recovery.Strong.Magnetic (info_mono)
open Recursion.Hop (spot cell spot_cell)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Insertion.Radial (Lowest)

variable {m : ℕ} (hc : c.val ≤ R.val) (hm : 8 ≤ width m)
    (X : readings (chamber 0 c)) (b : ↥(box m))

private theorem room (hm : 8 ≤ width m) (b : ↥(box m)) :
    (Recursion.Hop.cell m).val + Critical.Interaction.radius (Recursion.Hop.spot m b.val) ≤ unit.val := by
  rw [add_comm]
  exact spot_cell hm b.property

theorem displaced_eq :
    X.val ∘ affine Δ (Recursion.Hop.spot m b.val) (resizeTo R (Recursion.Hop.cell m)) =
      X.val ∘ affine Δ 0 (resizeTo R (Recursion.Hop.cell m)) ∘ Annulus.move (Recursion.Hop.spot m b.val) := by
  funext ω
  simp only [Function.comp_apply,affine,move_zero]

theorem displaced_mem (s : Radial.System Q Δ) (hc : c.val ≤ R.val) (hm : 8 ≤ width m)
    (X : readings (chamber 0 c)) (b : ↥(box m)) :
    X.val ∘ affine Δ (Recursion.Hop.spot m b.val) (resizeTo R (Recursion.Hop.cell m)) ∈
      readings (chamber 0 unit) := by
  let r := resizeTo R (Recursion.Hop.cell m)
  let x := Recursion.Hop.spot m b.val
  let Z := affine Δ x r
  change X.val ∘ Z ∈ readings (chamber 0 unit)
  refine ⟨?_,?_,?_⟩
  · dsimp only [Z,x,r]
    rw [displaced_eq]
    refine ((projected (Δ := Δ) hc X (Recursion.Hop.cell m)).translate _ (room hm b)).inside.mono
      (info_mono fun y hy => ?_) le_rfl
    change Critical.Interaction.radius (y - 0) < _
    rw [sub_zero]
    exact hy
  · obtain ⟨B,hB⟩ := X.property.2.1
    exact ⟨B,fun _ => hB _⟩
  · intro Ξ _ ρ _ Y G hY hG ht
    have hz := (preserving s x r).measurable
    refine X.property.2.2 Ξ ρ (fun n => Z ∘ Y n) (Z ∘ G)
      (fun n => hz.comp (hY n)) (hz.comp hG) (fun f => ?_)
    let g := SchwartzMap.compSubConstCLM ℝ x (Dilation.pull (reciprocalScale r) f)
    have h := Selection.Network.Height.Window.in_measure (fun n => (continuous_eval_const g).measurable.comp (hY n))
      (ht g) (tendsto_const_nhds (x := (1:ℝ))) (r.val^(Δ-3))
    simp only [one_mul] at h
    exact h

def displaced (s : Radial.System Q Δ) (hc : c.val ≤ R.val) (hm : 8 ≤ width m)
    (X : readings (chamber 0 c)) (b : ↥(box m)) : readings (chamber 0 unit) :=
  ⟨_,displaced_mem s hc hm X b⟩

def block (s : Radial.System Q Δ) (hc : c.val ≤ R.val) (hm : 8 ≤ width m)
    (X : readings (chamber 0 c)) : readings (chamber 0 unit) :=
  ((box m).card:ℝ)⁻¹ • ∑ b, displaced s hc hm X b

theorem block_val (ω : Field 2) :
    (block s hc hm X).val ω = ((box m).card:ℝ)⁻¹ *
      ∑ b : ↥(box m), X.val (affine Δ (Recursion.Hop.spot m b.val) (resizeTo R (Recursion.Hop.cell m)) ω) := by
  simp only [block,Submodule.coe_smul_of_tower,Submodule.coe_sum,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  rfl

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {v : Model Q Δ m A} {w : space Q Δ} {d : ℝ}

theorem displaced_read (o : Low.Observation v d w) (hw : Lowest w) :
    ⟪wall v.system (R := unit) le_rfl (displaced v.system hc hm X b),w⟫ =
      (Recursion.Hop.cell m).val^d * ⟪wall v.system hc X,w⟫ := by
  have hv := o.move hw (projected (Δ := Δ) hc X (Recursion.Hop.cell m))
    (wallLocal (R := unit) le_rfl (displaced v.system hc hm X b)) _ (room hm b)
    (displaced_eq (R := R) (Δ := Δ) X b)
  rw [show unit.val^d = 1 from Real.one_rpow d,one_mul,projected_read] at hv
  exact hv

theorem block_read (o : Low.Observation v d w) (hw : Lowest w) :
    ⟪wall v.system (R := unit) le_rfl (block v.system hc hm X),w⟫ =
      (Recursion.Hop.cell m).val^d * ⟪wall v.system hc X,w⟫ := by
  have hp : 0 < ((box m).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr
    ⟨0,Stress.Fixed.Construction.WallGate.origin_mem _⟩)
  rw [block,map_smul,map_sum,real_inner_smul_left,sum_inner]
  simp_rw [displaced_read hc hm X _ o hw]
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,inv_mul_cancel_left₀ hp.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end
