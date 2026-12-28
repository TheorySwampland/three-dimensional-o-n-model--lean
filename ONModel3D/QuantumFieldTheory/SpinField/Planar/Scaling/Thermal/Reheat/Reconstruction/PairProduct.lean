module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Price.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! The product of opposite-charge pair readings on a mesh has
the same inversion factor as the entire word. No short-distance
estimate is needed because each paired continuum point is distinct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open FirstZero.Ball (Away)
open Length (Band)
open UniqueCFT.Kelvin (positions)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
  {m : ℕ} {Δ : ℝ} {X : Config 2 (m + m)} {x y : Point 2}

def latticePair (β : ℝ) (A : Spacing) (x y : Point 2) : ℝ :=
  spinTwoPoint (XY.freeState β) (Collision.cell A y - Collision.cell A x)

def latticeProduct (β : ℝ) (A : Spacing) (X : Config 2 (m + m)) : ℝ :=
  ∏ i : Fin m, latticePair β A (X (i.castAdd m)) (X (i.natAdd m))

def pairProduct (Δ : ℝ) (X : Config 2 (m + m)) : ℝ :=
  ∏ i : Fin m, powerKernel Δ (X (i.castAdd m)) (X (i.natAdd m))

private theorem different (hi : Function.Injective X) (i : Fin m) :
    X (i.castAdd m) ≠ X (i.natAdd m) := by
  apply hi.ne
  intro he
  have := congrArg Fin.val he
  change i.val = m + i.val at this
  omega

theorem pairProduct_pos (Δ : ℝ) (hi : Function.Injective X) : 0 < pairProduct Δ X :=
  Finset.prod_pos fun i _ => powerKernel_pos Δ (different hi i)

theorem pairProduct_inverted (Δ : ℝ) (hx : Away X) :
    pairProduct Δ (positions X) = FirstZero.Ball.weight Δ X * pairProduct Δ X := by
  rw [pairProduct,pairProduct,FirstZero.Ball.weight, Fin.prod_univ_add,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  let y : Config 2 2 := ![X (i.castAdd m), X (i.natAdd m)]
  have hy : Away y := by
    intro j
    fin_cases j
    · exact hx _
    · exact hx _
  have he := FirstZero.Ball.power_positions Δ hy
  rw [FirstZero.Ball.weight, Fin.prod_univ_two] at he
  exact he

theorem pair_limit (h : Realization S b a z P) (hS : IsRawField S) (hs : Scales P Δ)
    (hxy : x ≠ y) :
    Tendsto (fun j => (z j).val^2 * latticePair (b j) (a j) x y)
      atTop (𝓝 (powerKernel Δ x y)) := by
  let Y : Config 2 2 := ![x,y]
  have hi : Function.Injective Y := Matrix.injective_pair_iff_ne.mpr hxy
  obtain ⟨_,_,_,_,_,_,hu⟩ := h.canonical hS hs
  have hv := Equator.Magnetic.rounded_limit h.fine (tendsto_const_nhds (x := Y))
  have ht := h.moving_component hS ![0,0] hi hv
  have he : componentKernel P 2 ![0,0] Y = powerKernel Δ x y := by
    exact (hu 0 0 x y hxy).trans (ite_eq_left rfl)
  erw [he] at ht
  refine ht.congr fun j => ?_
  have hf := Length.input (b j)
  simp only [mul_pow, Real.sq_sqrt zero_le_two, spinMoment, Fin.prod_univ_two, Y,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, latticePair]
  erw [hf.symmetric.coordinate_pair hf.reflected.stationary 0
    (Collision.cell (a j) x) (Collision.cell (a j) y)]
  norm_num only [show ((2:ℕ+):ℝ) = 2 by norm_num]
  ring

theorem product_limit (h : Realization S b a z P) (hS : IsRawField S) (hs : Scales P Δ)
    (hi : Function.Injective X) :
    Tendsto (fun j => (z j).val ^ (m + m) * latticeProduct (b j) (a j) X)
      atTop (𝓝 (pairProduct Δ X)) := by
  refine (tendsto_finsetProd Finset.univ fun i _ =>
    pair_limit h hS hs (different hi i)).congr fun j => ?_
  rw [Finset.prod_mul_distrib, Fin.prod_const, ← pow_mul, two_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction
end
