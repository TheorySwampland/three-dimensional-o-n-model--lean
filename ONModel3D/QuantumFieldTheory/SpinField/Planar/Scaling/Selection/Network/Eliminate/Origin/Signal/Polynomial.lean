module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Trim.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Table
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal

open Critical Filter MeasureTheory NonGaussian Stress QFTInfra.Foundation
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Multiple.Expansion.Window (Block Table)
open Recovery.Strong.Mesh (field)
open Equator.Rigid (normalizedLaw axialUnit)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {a : ℕ → Spacing} {X : ℕ → Observable} {R B : ℝ} {ι : Type} [Fintype ι]

/-- Each polynomial is fixed before the mesh limit. Windows in a
monomial may overlap and may be repeated. -/
def Polynomial (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily)
    (a : ℕ → Spacing) (X : ℕ → Observable) (Q : FieldLaw 2) (R B : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (A : Table ι), A.compact →
    (∀ j k x, x ∈ tsupport ⇑((A.term j).f k) → R < radius x) →
    ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
      |∫ σ, X i σ * A.value (field S (axialUnit hν) (a i) σ) ∂ν.toMeasure| ≤
        B * Cube.l2 (normalizedLaw Q).toMeasure A.value + ε

theorem norm_table {z : Spacing → Spacing} {μ : FieldLaw 2}
    (hS : IsRawField S) (hl : HasFieldLimit atTop (fun i => law ν S z (a i)) μ) (A : Table ι) :
    Tendsto (fun i => Cube.l2 ν.toMeasure (A.value ∘ field S z (a i)))
      atTop (𝓝 (Cube.l2 μ.toMeasure A.value)) := by
  let T := A.join A
  have he (φ : Field 2) : T.value φ = (A.value φ)^2 := by rw [sq]; exact Table.value_join ..
  have hi : WardMoments μ := wardMoments_of_limit hl
  have hm (i : ℕ) : WardMoments (law ν S z (a i)) := fun n g => (hl.2 n g).2.1 i
  have ht : Tendsto (fun i => ∫ φ, T.value φ ∂(law ν S z (a i)).toMeasure)
      atTop (𝓝 (∫ φ, T.value φ ∂μ.toMeasure)) := by
    rw [Table.expectation hi]
    refine (tendsto_finsetSum Finset.univ fun j _ =>
      ((hl.2 _ (T.term j).tests).2.2.const_mul (T.coeff j))).congr fun i =>
        (Table.expectation (hm i) T).symm
  suffices h : Tendsto (fun i => ∫ σ, (A.value (field S z (a i) σ))^2 ∂ν.toMeasure)
      atTop (𝓝 (∫ φ, A.value φ ^ 2 ∂μ.toMeasure)) from h.sqrt
  simp_rw [← he]
  refine ht.congr fun i => ?_
  have ha := (T.value_integrable (hm i)).aestronglyMeasurable
  rw [law,ProbabilityMeasure.toMeasure_map] at ha ⊢
  rw [integral_map ((lattice_scaled hS z (a i)).1.aemeasurable) ha]
  rfl

theorem norm_block {z : Spacing → Spacing} {μ : FieldLaw 2}
    (hS : IsRawField S) (hl : HasFieldLimit atTop (fun i => law ν S z (a i)) μ) (b : Block) :
    ∃ L, ∀ᶠ i in atTop, Cube.l2 ν.toMeasure (b.value ∘ field S z (a i)) ≤ L := by
  let A : Table Unit := ⟨fun _ => b,fun _ => 1⟩
  have he : A.value = b.value := by ext; simp [A,Table.value]
  have ht := norm_table hS hl A
  rw [he] at ht
  exact ⟨_,ht.eventually_le_const (lt_add_one _)⟩

/-- The continuum norm in the fixed-polynomial estimate can be
replaced by the ordinary norm of the very same lattice polynomial. -/
theorem Polynomial.lattice {hν : IsFreeBoundaryState betaChi ν}
    (h : Polynomial hν S a X Q R B) (hS : IsRawField S)
    (hl : HasFieldLimit atTop (fun i => law ν S (axialUnit hν) (a i)) (normalizedLaw Q))
    (A : Table ι) (hA : A.compact)
    (hf : ∀ j k x, x ∈ tsupport ⇑((A.term j).f k) → R < radius x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop,
      |∫ σ, X i σ * A.value (field S (axialUnit hν) (a i) σ) ∂ν.toMeasure| ≤
        B * Cube.l2 ν.toMeasure (A.value ∘ field S (axialUnit hν) (a i)) + ε := by
  have ht := (norm_table hS hl A).const_mul B
  filter_upwards [h A hA hf _ (half_pos hε),
    ht.eventually_const_lt (sub_lt_self _ (half_pos hε))] with i hi hj
  exact hi.trans (by linarith only [hj])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal
end
