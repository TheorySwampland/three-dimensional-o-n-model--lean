module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.RatioTest

/-! The magnetic ratio on the actual thermal orbit. Before any
dimension is known, the denominator is the measured product of
two-point readings, with precisely the given labeling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin

open Critical Critical.Interaction Filter NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Reheat.Reconstruction (latticePair latticeProduct ends)
open Equator.Rigid.Reflect (channel)
open Stress.Fusion.Charge (signs)
open Length (Band)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
    {m : ℕ} {X : Config 2 (m+m)} {x y : Point 2}

def pair (P : FieldLaw 2) (x y : Point 2) :=
  2 * Equator.Magnetic.kernel P 2 ![0,0] ![x,y]

def product (P : FieldLaw 2) (X : Config 2 (m+m)) :=
  ∏ i : Fin m, pair P (X (i.castAdd m)) (X (i.natAdd m))

def ratio (P : FieldLaw 2) (X : Config 2 (m+m)) := Reconstruction.value P X / product P X

theorem channel_eq (P : FieldLaw 2) (X : Config 2 (m+m)) :
    channel (Equator.Magnetic.kernel P) (signs m m) X = Reconstruction.value P X := rfl

theorem different (hi : Function.Injective X) (i : Fin m) :
    X (i.castAdd m) ≠ X (i.natAdd m) := by
  apply hi.ne
  intro he
  have := congrArg Fin.val he
  change i.val = m + i.val at this
  omega

theorem pair_eq (hS : IsRawField S) (hP : P ∈ family S) (hxy : x ≠ y) :
    pair P x y = profile P (Interaction.radius (x-y)) := by
  unfold pair
  erw [Axis.pair hS hP 0 0 hxy,ite_eq_left rfl,mul_div_cancel₀ _ two_ne_zero]

theorem positive (hS : IsRawField S) (hP : P ∈ family S)
    (hp : ∀ r > (0:ℝ), 0 < profile P r) (hi : Function.Injective X) :
    0 < product P X := by
  refine Finset.prod_pos fun i _ => ?_
  rw [pair_eq hS hP (different hi i)]
  exact hp _ (Collision.radius_pos (sub_ne_zero.mpr (different hi i)))

theorem pair_limit (h : Realization S b a z P) (hS : IsRawField S) (hxy : x ≠ y) :
    Tendsto (fun j => (z j).val ^ 2 * latticePair (b j) (a j) x y)
      atTop (𝓝 (pair P x y)) := by
  let Y : Config 2 2 := ![x,y]
  have hi : Function.Injective Y := Matrix.injective_pair_iff_ne.mpr hxy
  have hv := Equator.Magnetic.rounded_limit h.fine (tendsto_const_nhds (x := Y))
  refine ((h.moving hS ![0,0] hi hv).const_mul 2).congr fun j => ?_
  have hf := Length.input (b j)
  simp only [spinMoment,Fin.prod_univ_two,Y,Function.comp_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,latticePair]
  erw [hf.symmetric.coordinate_pair hf.reflected.stationary 0
    (Collision.cell (a j) x) (Collision.cell (a j) y)]
  norm_num only [show ((2:ℕ+):ℝ) = 2 by norm_num]
  ring

theorem product_limit (h : Realization S b a z P) (hS : IsRawField S)
    (hi : Function.Injective X) :
    Tendsto (fun j => (z j).val ^ (m+m) * latticeProduct (b j) (a j) X)
      atTop (𝓝 (product P X)) := by
  refine (tendsto_finsetProd Finset.univ fun i _ =>
    pair_limit h hS (different hi i)).congr fun j => ?_
  rw [Finset.prod_mul_distrib,Fin.prod_const,← pow_mul,two_mul]
  rfl

theorem ratio_limit (h : Realization S b a z P) (hS : IsRawField S)
    (hp : ∀ r > (0:ℝ), 0 < profile P r) (hi : Function.Injective X) :
    Tendsto (fun j => Reconstruction.quotient (b j) (a j) X) atTop (𝓝 (ratio P X)) := by
  refine ((h.signed_limit hS (ends m) hi).div (product_limit h hS hi)
    (positive hS ⟨_,_,_,h⟩ hp hi).ne').congr fun j => ?_
  exact mul_div_mul_left _ _ (pow_ne_zero _ (z j).property.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin
end
