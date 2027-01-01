module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Visibility.Point

/-! Positive compact test functions on the open upper half of the ball are stable under the one-sided finite differences. -/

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


structure Upper (f : RealTest) : Prop where
  compact : HasCompactSupport ⇑f
  positive : ∀ x, 0 ≤ f x
  support : ∀ x ∈ tsupport ⇑f, 0 < x 0 ∧ radius x < 1

namespace Upper
variable {f g : RealTest}

theorem zero : Upper 0 := by
  refine ⟨by unfold HasCompactSupport; simp,fun _ => le_rfl,?_⟩
  simp

theorem add (hf : Upper f) (hg : Upper g) : Upper (f+g) := by
  refine ⟨hf.compact.add hg.compact,fun x => add_nonneg (hf.positive x) (hg.positive x),
    fun x hx => ?_⟩
  rcases tsupport_add ⇑f ⇑g hx with h|h
  · exact hf.support x h
  exact hg.support x h

theorem smul (hf : Upper f) {t : ℝ} (ht : 0 ≤ t) : Upper (t • f) := by
  refine ⟨hf.compact.smul_left (f := fun _ => t),fun x => mul_nonneg ht (hf.positive x),
    fun x hx => hf.support x ?_⟩
  exact tsupport_smul_subset_right (fun _ => t) ⇑f hx

theorem sum {ι : Type*} {w : ι → RealTest} (h : ∀ i, Upper (w i)) (F : Finset ι) :
    Upper (∑ i ∈ F, w i) := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i F hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

def test (d : Scalar.Law Q c Δ) (hf : Upper f) : Test Q c :=
  ⟨f,hf.compact,hf.positive,fun x hx => (hf.support x hx).1,d.mem ⟨hf.compact,hf.positive⟩⟩

end Upper

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Visibility
end
