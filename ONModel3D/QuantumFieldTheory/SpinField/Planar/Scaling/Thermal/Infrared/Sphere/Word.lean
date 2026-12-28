module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic

/-! Reading the component kernel at moving lattice sites. Tensor entries
vanish identically on every row, including rows at different temperatures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction
open QFTInfra.CFT QFTInfra.CFT.ScalarStressKernel QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {n : ℕ} {y : Config 2 n} {Δ : ℝ}

def read (l : Fin 2 ⊕ Tensor) (s : Spin 2) : ℝ :=
  Sum.elim (fun j => s.val j) (fun _ => 0) l

def product (t : ℝ) (l : Fin n → Fin 2 ⊕ Tensor) (x : Fin n → Site)
    (σ : SpinConfiguration 2) : ℝ :=
  t ^ n * ∏ i, read (l i) (σ (x i))

theorem continuous_product (t : ℝ) (l : Fin n → Fin 2 ⊕ Tensor) (x : Fin n → Site) :
    Continuous (product t l x) := by
  refine continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
  cases l i with
  | inl j => exact (EuclideanSpace.proj j).continuous.comp (continuous_spin 2 (x i))
  | inr _ => exact continuous_const

theorem product_limit (h : Reheat.Realization S b a z P) (hS : IsRawField S)
    (l : Fin n → Fin 2 ⊕ Tensor) (hy : Function.Injective y) {x : ℕ → Fin n → Site}
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => ∫ σ, product (Real.sqrt 2 * (z k).val) l (x k) σ
      ∂(XY.freeState (b k)).toMeasure) atTop
        (𝓝 (magneticExtension (Reheat.componentKernel P) n l y)) := by
  rcases Stress.word_cases l with ⟨v,rfl⟩ | ⟨i,A,hi⟩
  · simp only [product,integral_const_mul,magneticExtension_spin]
    exact h.moving_component hS v hy hx
  · rw [magneticExtension_tensor _ hi]
    refine tendsto_const_nhds.congr fun _ => ?_
    change 0 = _
    symm
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun σ => ?_
    rw [product,Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi,read]),mul_zero]
    rfl

theorem centers_limit (ha : Vanishing a) (y : Config 2 n) :
    Tendsto (fun k => position (a k) ∘ (Collision.cell (a k) ∘ y)) atTop (𝓝 y) :=
  tendsto_pi_nhds.mpr fun i => (Collision.tendsto_rounded (y i)).comp (Ratio.tendsto_atBot_of_vanishing ha)

theorem permutation (h : Reheat.Realization S b a z P) (hS : IsRawField S)
    (n : ℕ) (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) (hy : Function.Injective y)
    (π : Equiv.Perm (Fin n)) :
    magneticExtension (Reheat.componentKernel P) n (l ∘ π) (y ∘ π) =
      magneticExtension (Reheat.componentKernel P) n l y := by
  refine tendsto_nhds_unique
    (product_limit h hS (l ∘ π) (hy.comp π.injective)
      (x := fun k => Collision.cell (a k) ∘ (y ∘ π)) (centers_limit h.fine (y ∘ π))) ?_
  apply (product_limit h hS l hy
    (x := fun k => Collision.cell (a k) ∘ y) (centers_limit h.fine y)).congr
  intro k
  apply integral_congr_ae
  exact Eventually.of_forall fun σ => congrArg ((Real.sqrt 2 * (z k).val) ^ n * ·)
    (Equiv.prod_comp π fun i => read (l i) (σ (Collision.cell (a k) (y i)))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere
end
