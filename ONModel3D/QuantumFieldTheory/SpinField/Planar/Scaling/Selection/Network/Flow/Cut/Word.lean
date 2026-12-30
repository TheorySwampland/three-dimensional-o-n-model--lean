module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Row
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! All separated words in the punctured unit ball, and their finite linear combinations, serve as common radial labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Critical hiding halfTurn
open Stress.Insertion.Radial
open Stress.Shear (emptyWord)
open Stress.Shear.Positive (vacuum)
open Equator.Rigid (normalizedKernel)
open Letter.Packet.Field.Annulus.Symmetry
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped InnerProductSpace

abbrev Label := Eliminate.Label 0 1

abbrev Combination := Label →₀ ℝ

def label (w : Word) : Label :=
  ⟨w,fun i => ⟨Stress.Geometry.radius_pos (w.nonzero i),w.inside i⟩⟩

def blank : Label := label emptyWord

def evaluate {E : Type*} [AddCommGroup E] [Module ℝ E] (u : Label → E) :
    Combination →ₗ[ℝ] E := Finsupp.linearCombination ℝ u

theorem evaluate_single {E : Type*} [AddCommGroup E] [Module ℝ E] (u : Label → E)
    (a : ℝ) (w : Label) : evaluate u (Finsupp.single w a) = a • u w :=
  Finsupp.linearCombination_single ℝ (v := u) _ _

def reference (Q : FieldLaw 2) (Δ : ℝ) : Combination →ₗ[ℝ] space Q Δ :=
  evaluate (Eliminate.pointVector Q Δ)

theorem reference_apply (Q : FieldLaw 2) (Δ : ℝ) (c : Combination) :
    reference Q Δ c = Uniqueness.Rank.Radial.Projection.combine
      (Eliminate.pointVector Q Δ) c := rfl

theorem reference_blank (Q : FieldLaw 2) (Δ a : ℝ) :
    reference Q Δ (Finsupp.single blank a) = a • vacuum (normalizedKernel Q) Δ :=
  evaluate_single _ _ _

theorem reference_dense (Q : FieldLaw 2) (Δ : ℝ) : DenseRange (reference Q Δ) := by
  let V := LinearMap.range (reference Q Δ)
  change Dense (V : Set (space Q Δ))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  apply inner_vector_ext
  intro w
  rw [inner_zero_left]
  apply Submodule.inner_left_of_mem_orthogonal _ hx
  refine ⟨Finsupp.single (label w) 1,?_⟩
  rw [reference,evaluate_single,one_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
