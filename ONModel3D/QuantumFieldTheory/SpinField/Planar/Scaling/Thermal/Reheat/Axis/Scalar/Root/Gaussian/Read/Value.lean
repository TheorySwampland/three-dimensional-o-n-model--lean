module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Anchor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Point.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The value of one net level in the unit of a zoomed mesh. It exists for
fine nets, it is unique, and two values are compared by the bounds between
adjacent nets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress (position)
open Read (Apart Row)
open scoped Topology

variable (d : Design) {S : LatticeFamily} {K : Set (FieldLaw 2)} {Q : FieldLaw 2}
    {U q γ ρ η c C r : ℝ} {n j : ℕ}

/-- The number V is the reading of the level j on every realization whose
mesh is the given zoom of the mesh of the net. -/
def Level (S : LatticeFamily) (Q : FieldLaw 2) (r : ℝ) (hr : 0 < r) (j : ℕ) (l : Fin n → Fin 2)
    (y : Config 2 n) (i t : Fin 3) (V : ℝ) : Prop :=
  ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing) (w : ℕ → Fin n → Site),
    Realization S b (zoomMesh r hr ∘ a) z Q →
    Tendsto (fun k => position (zoomMesh r hr (a k)) ∘ w k) atTop (𝓝 y) →
    Tendsto (fun k => entry (b k) (z k) (d.zoom (b k) (a k) (zoomMesh r hr (a k)) j i t) l (w k))
      atTop (𝓝 V)

theorem entry_zoom (b : Length.Band) (z a u : Spacing) (j : ℕ) (i t : Fin 3)
    (l : Fin n → Fin 2) (w : Fin n → Site) : entry b z (d.zoom b a u j i t) l w =
      (u.val^3)⁻¹ * entry b z (d.cell b (level a j) (fraction j) i t) l w :=
  Read.entry_smul b z _ _ l w

theorem mesh_vanishing (hr : 0 < r) {a : ℕ → Spacing} (h : Vanishing (zoomMesh r hr ∘ a)) :
    Vanishing a := by
  have h₁ := Tendsto.const_mul r (show Tendsto (fun k => r⁻¹ * (a k).val) atTop (𝓝 0) from h)
  rw [mul_zero] at h₁
  refine h₁.congr fun k => ?_
  field_simp

theorem level_exists (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (hr : 0 < r) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hsize : 204 * (r⁻¹ * fraction j) * d.trim j ≤ ρ) (Q : FieldLaw 2) (l : Fin n → Fin 2)
    {y : Config 2 n} (hy : Apart (2*ρ) y) (i t : Fin 3) : ∃ V, d.Level S Q r hr j l y i t V := by
  let s : Spacing := ⟨r⁻¹ * fraction j,mul_pos (inv_pos.mpr hr) (fraction_pos j)⟩
  obtain ⟨V,hV⟩ := d.level_limit (t := s) hS hg hη hc hC (fraction_pos j) (fraction_le j) hρ hρ'
    hsize Q i t l hy
  refine ⟨V,fun b a z w h hw => ?_⟩
  refine (hV ⟨b,zoomMesh r hr ∘ a,z,w,h,hw⟩ (fun k => level (a k) j) ?_).congr fun k =>
    (d.entry_zoom (b k) (z k) (a k) (zoomMesh r hr (a k)) j i t l (w k)).symm
  refine ((span_physical (mesh_vanishing hr h.fine) j).const_mul r⁻¹).congr fun k => ?_
  change r⁻¹ * ((a k).val * (level (a k) j * fraction j)) =
    r⁻¹ * (a k).val * (level (a k) j * fraction j)
  ring

/-- Every law of the family has a row for given outer points. -/
theorem exists_row (hQ : Q ∈ family S) (y : Config 2 n) : Nonempty (Row S Q y) := by
  obtain ⟨b,a,z,h⟩ := hQ
  refine ⟨⟨b,a,z,fun k => Collision.cell (a k) ∘ y,h,tendsto_pi_nhds.mpr fun i => ?_⟩⟩
  exact (Collision.tendsto_rounded (y i)).comp
    (NonGaussian.Ratio.tendsto_atBot_of_vanishing h.fine)

/-- The mesh of the net for a given unit mesh. -/
def netMesh (r : ℝ) (hr : 0 < r) (u : Spacing) : Spacing := zoomMesh r⁻¹ (inv_pos.mpr hr) u

theorem zoom_netMesh (hr : 0 < r) (u : Spacing) : zoomMesh r hr (netMesh r hr u) = u :=
  Subtype.ext (by
    change r⁻¹ * (r⁻¹⁻¹ * u.val) = u.val
    field_simp)

theorem Level.on_row {hr : 0 < r} {l : Fin n → Fin 2} {y : Config 2 n} {i t : Fin 3} {V : ℝ}
    (h : d.Level S Q r hr j l y i t V) (s : Row S Q y) :
    Tendsto (fun k => ((s.a k).val^3)⁻¹ * entry (s.b k) (s.z k)
      (d.cell (s.b k) (level (netMesh r hr (s.a k)) j) (fraction j) i t) l (s.w k)) atTop
        (𝓝 V) := by
  have hz : zoomMesh r hr ∘ (netMesh r hr ∘ s.a) = s.a :=
    funext fun k => zoom_netMesh hr (s.a k)
  have h₁ := h s.b (netMesh r hr ∘ s.a) s.z s.w (by rw [hz]; exact s.real)
    (s.near.congr fun k => by rw [Function.comp_apply,zoom_netMesh])
  refine h₁.congr fun k => ?_
  rw [entry_zoom,Function.comp_apply,zoom_netMesh]

theorem Level.unique {hr : 0 < r} {l : Fin n → Fin 2} {y : Config 2 n} {i t : Fin 3} {V V' : ℝ}
    (h : d.Level S Q r hr j l y i t V) (h' : d.Level S Q r hr j l y i t V') (hQ : Q ∈ family S) :
    V = V' := by
  obtain ⟨s⟩ := exists_row hQ y
  exact tendsto_nhds_unique (h.on_row d s) (h'.on_row d s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
