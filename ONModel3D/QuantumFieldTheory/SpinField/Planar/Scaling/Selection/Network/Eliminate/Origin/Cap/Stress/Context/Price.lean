module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Pair
import Mathlib.Tactic.Ring

/-! Uniform control of finite linear combinations in the unit frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension magneticExtension_spin)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
open Planar.Stress.WardFlux
open Planar.Stress.WardFlux.Single
open Planar.Stress.Visible.Spin (Family)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff RealInnerProductSpace

open Planar.Stress.Fixed (Observable)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable} {U : Ultrafilter ℕ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

namespace Calm

variable {A B : ℝ} {Y Z : Table}

theorem mono (h : Calm hν F p Q Δ A Y) (hAB : A ≤ B) : Calm hν F p Q Δ B Y :=
  ⟨⟨h.clean,h.moved.mono hAB,h.priced.mono hAB⟩,h.inner,h.half.mono hAB⟩

theorem smul (h : Calm hν F p Q Δ A Y) (r : ℝ) : Calm hν F p Q Δ (|r| * A) (r • Y) :=
  ⟨⟨Submodule.smul_mem _ _ h.clean,h.moved.smul r,h.priced.smul r⟩,
    Submodule.smul_mem _ _ h.inner,h.half.smul r⟩

theorem add (h : Calm hν F p Q Δ A Y) (k : Calm hν F p Q Δ B Z) : Calm hν F p Q Δ (A+B) (Y+Z) :=
  ⟨⟨Submodule.add_mem _ h.clean k.clean,h.moved.add k.moved,h.priced.add k.priced⟩,
    Submodule.add_mem _ h.inner k.inner,h.half.add k.half⟩

theorem sub (h : Calm hν F p Q Δ A Y) (k : Calm hν F p Q Δ B Z) : Calm hν F p Q Δ (A+B) (Y-Z) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (-1))

theorem zero (hA : 0 ≤ A) : Calm hν F p Q Δ A 0 := by
  refine ⟨⟨zero_mem _,Table.Moved.zero.mono hA,?_⟩,zero_mem _,Table.Moved.zero.mono hA⟩
  intro m ε hε
  refine .of_forall fun i => ?_
  have hz := Planar.Stress.Fixed.prediction_smul 0 (0 : Observable) (m.radius i)
  rw [Mesh.read,sample_zero]
  rw [zero_smul,abs_zero,zero_mul] at hz
  exact hz.trans_le (add_nonneg hA hε.le)

theorem sum {Z : Fin 3 → Table} (h : ∀ i, Calm hν F p Q Δ A (Z i)) :
    Calm hν F p Q Δ (3*A) (∑ i, Z i) := by
  rw [Fin.sum_univ_three,show 3*A = A+A+A by ring]
  exact ((h 0).add (h 1)).add (h 2)

theorem contraction {Z : Fin 3 → Fin 3 → Table} {c : Fin 3 → Fin 3 → ℝ}
    (h : ∀ i j, Calm hν F p Q Δ A (Z i j)) (hA : 0 ≤ A) (hc : ∀ i j, |c i j| ≤ B) :
    Calm hν F p Q Δ (3*(3*(B*A))) (∑ i, ∑ j, c i j • Z i j) :=
  sum fun i => sum fun j => ((h i j).smul _).mono (mul_le_mul_of_nonneg_right (hc i j) hA)

end Calm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
