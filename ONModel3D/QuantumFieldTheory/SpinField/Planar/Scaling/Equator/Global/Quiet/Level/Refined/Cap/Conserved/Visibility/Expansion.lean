module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Visibility.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Series

/-! Replicating a positive interior test in the exponential series places the reflected exterior record in the one-colour space. -/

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


theorem inside (d : Scalar.Law Q c Δ) (ha : Cayley.Far a) (n : ℕ) :
    Interior (Ward.copies (Cayley.radial d a).f n) := by
  refine ⟨fun _ => Channel.good false _,fun i x hx => ?_⟩
  have h : Critical.Interaction.radius (x-0) < 1 := Channel.interior d false ha hx
  rwa [sub_zero,Stress.Geometry.interaction_radius] at h

theorem output (h : Joint Q) (d : Scalar.Law Q c Δ) (ha : Cayley.Far a) :
    Channel.output s false ha ∈ monochrome Q Δ := by
  refine Submodule.topologicalClosure_minimal (monochrome Q Δ) le_rfl (closed Q Δ) ?_
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).mpr fun z hz => ?_
  let f := (Cayley.radial d a).f
  have h₀ (n : ℕ) : ⟪chart s h 0 unit z,raw s.regular.products (Ward.copies f n)⟫ = 0 := by
    let w : Atom := ⟨_,inside d ha n⟩
    rw [real_inner_comm,show Ward.copies f n = w.val from rfl,read s h z w]
    exact hz _ (smear s w rfl)
  rw [real_inner_comm,← Channel.common s d false ha,← Plane.Vertex.chart_inner s 0 unit h,
    real_inner_comm]
  have he := Ward.expansion s (chart s h 0 unit z) c f (Cayley.radial d a).support
  simp only [h₀,mul_zero] at he
  exact he.unique hasSum_zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Visibility
end
