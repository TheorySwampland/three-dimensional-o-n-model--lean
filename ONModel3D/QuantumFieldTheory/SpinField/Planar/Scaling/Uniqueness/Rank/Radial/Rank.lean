module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Cyclic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Compact

/-! Detection of the magnetic cubic layer over the cluster set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial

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

open Module Filter Submodule

/-- Multiplicity of magnetic vectors in the indicated sector at
exactly heat eigenvalue exp(-3). -/
def count (C : ∀ x, Submodule ℝ (H d x)) (x : ↥(clusterLaws ν S p)) : ℕ :=
  finrank ℝ ↥(C x ⊓ level (step d x) 3)

theorem sectors (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (ht : Current.BoundedTwist)
    {I : Type*} (u : ∀ x, I → H d x) {C : ∀ x, Submodule ℝ (H d x)}
    (hm : ∀ (n : ℕ) i j, Continuous (fun x => ⟪(step d x ^ n) (u x i),u x j⟫_ℝ))
    (hc : ∀ x, Cut.cyclic (step d x) (u x) ≤ C x)
    (hd : ∀ x, Cut.Detects (step d x) (Real.exp (-3)) (C x) (u x)) :
    Dense {x | ∀ᶠ y in 𝓝 x, count d C y = count d C x} := by
  let := Equator.clusterLaws_metrizable hν hS hp
  let := isCompact_iff_compactSpace.mp (Equator.clusterLaws_compact hν hS hp)
  let : ∀ x, FiniteDimensional ℝ (band (step d x) 4) := fun x =>
    finite_band d hν hp hb ht x _
  exact detected (heat d hν hp hb ht) hm hc hd

/-- In particular all point words together give the full magnetic
multiplicity, with no symmetry restrictions on the cubic vectors. -/
theorem magnetic (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (ht : Current.BoundedTwist) :
    Dense {x | ∀ᶠ y in 𝓝 x,
      finrank ℝ (level (step d y) 3) = finrank ℝ (level (step d x) 3)} := by
  have h := sectors d hν hp hb ht (atom d) (C := fun _ => ⊤) (gram_atom d hν hS hp)
    (fun _ => le_top) (fun x => detects d x _ _)
  have he (x) : count d (fun _ => ⊤) x = finrank ℝ (level (step d x) 3) :=
    congrArg (fun C : Submodule ℝ (H d x) => finrank ℝ C) (top_inf_eq _)
  exact h.mono fun x hx => Filter.Eventually.mono hx fun y hy =>
    (he y).symm.trans (hy.trans (he x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial
end
