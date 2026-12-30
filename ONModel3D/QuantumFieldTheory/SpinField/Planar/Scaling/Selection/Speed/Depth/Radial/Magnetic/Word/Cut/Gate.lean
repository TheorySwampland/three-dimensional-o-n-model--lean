module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Lattice
public import Mathlib.Data.Matrix.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Decay

/-! Write the actual subtraction as a finite matrix contraction. The
entries of the lattice gate are the entries of the inverse operator
in the same orthonormal basis as the measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut

open Critical Network NonGaussian MeasureTheory Stress.Fixed
open Network.Eliminate.Wall (Test Outer row column channel erase)
open Finset
open scoped Classical Ring InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2} {Δ d : ℝ}
    {κ : Type} [Fintype κ] [FiniteDimensional ℝ (Eliminate.low Q Δ d)] {r : ℕ}
    (e : OrthonormalBasis κ ℝ (Eliminate.low Q Δ d)) (F : κ → Test r) (G : κ → Outer)

namespace Lattice

def gram (ν : ProbabilityMeasure (SpinConfiguration 2)) (F : κ → Test r) (G : κ → Outer) :
    Matrix κ κ ℝ := Matrix.of fun i j =>
  ∫ σ, (G i).val σ * (F j).val σ ∂ν.toMeasure

def gate (ν : ProbabilityMeasure (SpinConfiguration 2)) (F : κ → Test r) (G : κ → Outer) :
    Matrix κ κ ℝ := Matrix.of fun i j => ⟪e i,(channel e ν F G)⁻¹ʳ (e j)⟫_ℝ

theorem gram_gate [DecidableEq κ] (h : IsUnit (channel e ν F G)) :
    gram ν F G * gate e ν F G = 1 := by
  let A := channel e ν F G
  ext i j
  have he : A (A⁻¹ʳ (e j)) = e j :=
    congrArg (fun T : Eliminate.low Q Δ d →L[ℝ] Eliminate.low Q Δ d => T (e j))
      (Ring.mul_inverse_cancel _ h)
  have ht (k) : gram ν F G i k = ⟪e i,A (e k)⟫_ℝ :=
    (Eliminate.Wall.channel_entry e ν F G i k).symm
  rw [Matrix.mul_apply,Matrix.one_apply]
  calc
    _ = ⟪e i,A (∑ k, ⟪e k,A⁻¹ʳ (e j)⟫_ℝ • e k)⟫_ℝ := by
      rw [map_sum,inner_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [ht,map_smul,mul_comm]
      exact (real_inner_smul_right (e i) (A (e k)) _).symm
    _ = _ := by rw [e.sum_repr',he,e.inner_eq_ite]

theorem erase_formula (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Test r)
    (σ : SpinConfiguration 2) :
    (erase e ν F G X).val σ = X.val σ -
      ∑ i, (F i).val σ * ∑ j, gate e ν F G i j *
        (∫ τ, (G j).val τ * X.val τ ∂ν.toMeasure) := by
  rw [Eliminate.Wall.erase_apply,Eliminate.Wall.column_apply,Eliminate.Wall.row_apply]
  simp only [map_sum,map_smul,inner_sum,
    Submodule.coe_sub,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  exact real_inner_smul_right (e i) ((channel e ν F G)⁻¹ʳ (e j)) _

variable {α β : Type} {f : α → Observable} {N : β → ℝ} {o : Site}

structure Fits (ν : ProbabilityMeasure (SpinConfiguration 2))
    (f : α → Observable) (N : β → ℝ) (o : Site) (W : Wall α β κ) : Prop where
  inside : ∀ i σ, live ν f N (W.inside i) σ =
    (F i).val (StatisticalMechanics.shift o σ)
  outside : ∀ i σ, live ν f N (W.outside i) σ =
    (G i).val (StatisticalMechanics.shift o σ)
  gate : ∀ i j, N (W.key i j) = Lattice.gate e ν F G i j

theorem Fits.erase {W : Wall α β κ} (h : Fits e F G ν f N o W)
    (hν : IsFreeBoundaryState betaChi ν) (hf : ∀ i, IsBoundedObservable (f i))
    (P : Program α β) (X : Test r)
    (hp : ∀ σ, live ν f N P σ = X.val (StatisticalMechanics.shift o σ))
    (σ : SpinConfiguration 2) :
    live ν f N (W.erase P) σ =
      (Eliminate.Wall.erase e ν F G X).val (StatisticalMechanics.shift o σ) := by
  rw [erase_formula,← hp,live,Wall.value_erase]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← h.inside]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  exact congrArg₂ (· * ·) (h.gate i j)
    (shifted hν hf o (W.outside j) P (G j).property X.property.1 (h.outside j) hp)

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut
end
