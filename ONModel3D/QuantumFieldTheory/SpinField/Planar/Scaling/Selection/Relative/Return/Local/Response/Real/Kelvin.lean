module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Transport

/-! Two identities tested on punctured words give the corresponding
identity between arbitrary square-integrable local observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical MeasureTheory Filter Stress Finset
open Letter.Packet.Field Letter.Packet.Field.Plane
open Letter.Packet.Field.Plane.Vertex (offPole Punctured invertObservation within_good good_within)
open Letter.Packet.Field.Annulus.Symmetry (mem_eigen fixedEigen)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Stress.Insertion.Radial (Eigen Lowest)
open Stress.Multiple.Expansion.Window (Block kelvin kelvin_acts)
open Stress.Shear.Net.Window (raw)
open Current.Lattice.Unique (Within regionSpace raw_mem)
open Recovery.Strong.Magnetic (info info_mono)
open scoped Classical RealInnerProductSpace Topology

variable {Q : FieldLaw 2} {Δ : ℝ} {q : ℕ} (u : Radial.System Q Δ)

local notation "G" => magneticExtension (normalizedKernel Q)
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "obs" => raw u.regular.products

variable {U V : Set (Point 2)}

theorem invert_within {a : Block} (hU : U ⊆ offPole) (h : ∀ x ∈ U, inversion x ∈ V)
    (ha : Within U a) : Within V (a.invert Δ) := by
  have hg := within_good (ha.mono hU)
  intro i
  refine ⟨(hg.invert Δ).compact i,fun y hy => ?_⟩
  obtain ⟨v,hv,rfl⟩ := (kelvin_acts Δ).support (hg i) hy
  exact h v ((ha i).2 hv)

theorem join_within {a b : Block} (ha : Within U a) (hb : Within U b) :
    Within U (a.join b) := by
  intro i
  change Fin (a.n+b.n) at i
  cases i using Fin.addCases with
  | left i => simpa only [Block.join,Fin.append_left] using ha i
  | right i => simpa only [Block.join,Fin.append_right] using hb i

private theorem extend_word {X Y Z : Radial.Ambient Q} {c : ℝ}
    (hX : AEStronglyMeasurable[info U] X μ)
    (h : ∀ a, Within U a → ⟪Y,obs a⟫ = c * ⟪Z,obs a⟫) :
    ⟪Y,X⟫ = c * ⟪Z,X⟫ := by
  let L := innerSL ℝ Y - c • innerSL ℝ Z
  have hL : regionSpace u.regular.products U ≤ L.ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) L.isClosed_ker
    rintro _ ⟨a,ha,rfl⟩
    exact sub_eq_zero.mpr (h a ha)
  exact sub_eq_zero.mp (hL (Annulus.region_ae u.regular hX))

private theorem dual_word (X : Punctured u) {a : Block} (ha : a.good) :
    ⟪(invertObservation u X).val,obs a⟫ = ⟪X.val,obs (a.invert Δ)⟫ := by
  let A : Punctured u := ⟨obs a,raw_mem _ (good_within ⟨a,ha⟩)⟩
  have he : ⟪(invertObservation u X).val,A.val⟫ = ⟪X.val,(invertObservation u A).val⟫ :=
    Vertex.invert_inner_swap u X A
  rw [Vertex.invertObservation_word u A ha rfl] at he
  exact he

/-- Exchange a product in one region against an insertion in the other
using the same Kelvin isometry on the two records. -/
theorem kelvin_exchange {X Y Z W : Radial.Ambient Q} {c d : ℝ}
    (hU : U ⊆ offPole) (hV : V ⊆ offPole)
    (hX : AEStronglyMeasurable[info U] X μ) (hY : AEStronglyMeasurable[info V] Y μ)
    (h₁ : ∀ a, Within U a → ⟪Y,obs (a.invert Δ)⟫ = c * ⟪Z,obs a⟫)
    (h₂ : ∀ a, Within V a → ⟪W,obs a⟫ = d * ⟪X,obs (a.invert Δ)⟫) :
    ⟪Y,W⟫ = c*d * ⟪Z,X⟫ := by
  let P : Punctured u := ⟨X,Annulus.region_ae u.regular (hX.mono (info_mono hU))⟩
  let B : Punctured u := ⟨Y,Annulus.region_ae u.regular (hY.mono (info_mono hV))⟩
  have hp : ⟪(invertObservation u B).val,X⟫ = c * ⟪Z,X⟫ :=
    extend_word u hX fun a ha => (dual_word u B (within_good (ha.mono hU))).trans (h₁ a ha)
  have hq : ⟪W,Y⟫ = d * ⟪(invertObservation u P).val,Y⟫ :=
    extend_word u hY fun a ha => (h₂ a ha).trans
      (congrArg (d * ·) (dual_word u P (within_good (ha.mono hV))).symm)
  have hs : ⟪Y,(invertObservation u P).val⟫ = ⟪(invertObservation u B).val,X⟫ :=
    (Vertex.invert_inner_swap u B P).symm
  rw [real_inner_comm W Y,hq,real_inner_comm Y (invertObservation u P).val,hs,hp]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
