module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Covariance.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Word

/-! Invariant color tensors on a fixed configuration of insertions.
Both the tests and the matrix elements use the full real orthogonal
group of the two spin coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin

open Critical MeasureTheory
open NonGaussian (betaChi)
open Thermal
open Thermal.Crossing (Spectrum)
open Selection.Threshold Selection.Threshold.Transport
open Stress Stress.Insertion.Radial
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {hS : IsRawField S}
    {Δ : ↥(clusterLaws ν S p) → ℝ} {σ : ↥(clusterLaws ν S p) → Spectrum}
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))

abbrev Frame := SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2

abbrev Color (m : ℕ) := Fin m → Fin 2

def Invariant {m : ℕ} (c : Color m → ℝ) : Prop :=
  ∀ (U : Frame) (i : Color m), c i = ∑ j, coefficient U i j * c j

theorem Invariant.column {m : ℕ} {c : Color m → ℝ} (h : Invariant c)
    (U : Frame) (j : Color m) : ∑ i, c i * coefficient U i j = c j := by
  rw [h U.symm j]
  exact Finset.sum_congr rfl fun i _ => by rw [coefficient_symm,mul_comm]

def recolor (a : Word) (i : Color a.length) : Word := { a with label := i }

/-- A preparation may contract any finite configuration of spin
insertions against a fixed invariant tensor. -/
structure Test where
  a : Word
  c : Color a.length → ℝ
  fixed : Invariant c

def Test.raw (t : Test) : Raw :=
  ∑ i, t.c i • Insertion.Radial.raw (recolor t.a i)

def prepare (x : ↥(clusterLaws ν S p)) (t : Test) : H d x :=
  lin (atom d x) t.raw

theorem prepare_eq (x : ↥(clusterLaws ν S p)) (t : Test) :
    prepare d x t = ∑ i, t.c i • atom d x (recolor t.a i) := by
  simp only [prepare,Test.raw,map_sum,map_smul,lin_raw]

def read (x : ↥(clusterLaws ν S p)) (v : H d x) (a : Word) (i : Color a.length) : ℝ :=
  ⟪atom d x (recolor a i),v⟫_ℝ

/-- Internal invariance is imposed on every point-word matrix
element. The words need not be part of a basis. -/
def fixed (x : ↥(clusterLaws ν S p)) : Submodule ℝ (H d x) where
  carrier := {v | ∀ a, Invariant (read d x v a)}
  zero_mem' := by intro a U i; simp [read]
  add_mem' := by
    intro v w hv hw a U i
    simp only [read, inner_add_right, mul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (hv a U i) (hw a U i)
  smul_mem' := by
    intro r v hv a U i
    simp only [read, real_inner_smul_right]
    change r * read d x v a i = _
    rw [hv a U i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin
end
