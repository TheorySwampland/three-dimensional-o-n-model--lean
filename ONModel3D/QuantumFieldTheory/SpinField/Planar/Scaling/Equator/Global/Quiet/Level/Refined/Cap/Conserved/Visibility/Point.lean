module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Channel.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Chart
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Smear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Pull

/-! A closed space of radial states of a single magnetic colour contains all corresponding windows, including overlapping ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Visibility

open Critical QFTInfra.Foundation Filter MeasureTheory
open Selection.Letter.Packet.Field
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Insertion.Radial (Good state)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (Atom Interior packet radial raw)
open Plane.Vertex (Joint unit chart)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Scalar (Test)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ c : ℝ} {a : Test Q c} {n : ℕ}
local notation "G₀" => Stress.magneticExtension (normalizedKernel Q)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
variable (s : Radial.System Q Δ)


def monochrome (Q : FieldLaw 2) (Δ : ℝ) : Submodule ℝ (Uniqueness.Rank.Radial.Wall.Read.space Q Δ) :=
  (Submodule.span ℝ {z | ∃ (n : ℕ) (y : Config 2 n), Good y ∧
    z = state (Stress.magneticExtension (normalizedKernel Q)) Δ (fun _ : Fin n => 0) y}).topologicalClosure

theorem closed (Q : FieldLaw 2) (Δ : ℝ) :
    IsClosed (monochrome Q Δ : Set (Uniqueness.Rank.Radial.Wall.Read.space Q Δ)) :=
  isClosed_closure

theorem point (y : Config 2 n) : state G₀ Δ (fun _ : Fin n => 0) y ∈ monochrome Q Δ := by
  by_cases hy : Good y
  · exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n,y,hy,rfl⟩)
  rw [state,dite_eq_right hy]
  exact Submodule.zero_mem _

include s in
theorem smear (a : Atom) (ha : a.val.l = fun _ => 0) :
    Plane.Vertex.atom Q Δ a ∈ monochrome Q Δ := by
  have hf := Stress.Shear.Net.Window.packet_measurable s.geometry.conformal a.val
  have hi := (Stress.Shear.Net.Window.packet_gram s.regular.products s.moments
    s.geometry.conformal a.property a.property).1
  refine (closed Q Δ).mem_of_tendsto (Stress.Shear.Net.Packet.approx_limit hf hi)
    (.of_forall fun k => Current.Lattice.Unique.integral_mem_closed (closed Q Δ)
      (Stress.Shear.Net.Packet.cut_integrable hf k) fun x => ?_)
  rw [Stress.Shear.Net.Packet.cut,Set.indicator]
  split
  · exact Submodule.smul_mem (monochrome Q Δ) (Stress.Shear.Net.Window.mass a.val.f x)
      (show state G₀ Δ a.val.l x ∈ monochrome Q Δ by
      rw [ha]
      exact point x)
  exact Submodule.zero_mem _

theorem read (h : Joint Q) (z : E) (a : Atom) :
    ⟪raw s.regular.products a.val,chart s h 0 unit z⟫ =
      ⟪Plane.Vertex.atom Q Δ a,z⟫ := by
  change ⟪(Channel.word s a).val,_⟫ = _
  rw [Channel.word_inside,Plane.Vertex.chart_inner,Plane.Vertex.read_inside]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Visibility
end
