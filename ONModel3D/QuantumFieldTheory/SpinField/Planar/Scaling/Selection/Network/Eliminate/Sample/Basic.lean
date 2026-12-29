module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Spin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project

/-! The fixed finite rows are read in the deterministic axial lattice unit.
An inner word is retained when all of its rounded sites fit in the wall.
An exterior word is inverted and carries its radial reflection factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample

open Critical NonGaussian MeasureTheory Stress Stress.Fixed QFTInfra.Foundation
open Stress.Insertion.Radial (Word)
open Stress.Fixed.Construction.ContactGrid (spinWord spinWord_bounded)
open Equator.Rigid (axialUnit)
open Collision (cell)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

def sites (a : Spacing) (w : Word) : Fin w.length → Site := cell a ∘ w.point

def outsideSites (a : Spacing) (w : Word) : Fin w.length → Site := cell a ∘ w.outer

def innerWord (a : Spacing) (r : ℕ) (w : Word) : Wall.Test r := by
  classical
  exact if h : ∀ i, sites a w i ∈ box r then
    ⟨spinWord (axialUnit hν) a w.label (sites a w), spinWord_bounded _ _ _ _, fun _ _ he => by
      unfold spinWord
      exact Finset.prod_congr rfl fun i _ => by rw [he _ (h i)]⟩ else 0

theorem innerWord_apply {a : Spacing} {r : ℕ} {w : Word} (h : ∀ i, sites a w i ∈ box r) :
    (innerWord hν a r w).val = spinWord (axialUnit hν) a w.label (sites a w) := by
  simp only [innerWord, dite_eq_left h]

def outerWord (a : Spacing) (Δ : ℝ) (w : Word) : Wall.Outer :=
  ⟨(w.scale Δ)⁻¹ • spinWord (axialUnit hν) a w.label (outsideSites a w),
    (spinWord_bounded _ _ _ _).smul _⟩

variable {a₁ b₁ : ℝ}

def inner (a : Spacing) (r : ℕ) (c : Label a₁ b₁ →₀ ℝ) : Wall.Test r :=
  ∑ w : c.support, c w.val • innerWord hν a r w.val.val

def outer (a : Spacing) (Δ : ℝ) (d : Label a₁ b₁ →₀ ℝ) : Wall.Outer :=
  ⟨fun σ => ∑ w : d.support, d w.val * (outerWord hν a Δ w.val.val).val σ,
    IsBoundedObservable.sum _ fun w => ((outerWord hν a Δ w.val.val).property).smul _⟩

theorem inner_apply (a : Spacing) (r : ℕ) (c : Label a₁ b₁ →₀ ℝ) (σ : SpinConfiguration 2) :
    (inner hν a r c).val σ =
      ∑ w : c.support, c w.val * (innerWord hν a r w.val.val).val σ := by
  simp only [inner, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem outer_apply (a : Spacing) (Δ : ℝ) (d : Label a₁ b₁ →₀ ℝ) (σ : SpinConfiguration 2) :
    (outer hν a Δ d).val σ =
      ∑ w : d.support, d w.val * (outerWord hν a Δ w.val.val).val σ := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample
end
