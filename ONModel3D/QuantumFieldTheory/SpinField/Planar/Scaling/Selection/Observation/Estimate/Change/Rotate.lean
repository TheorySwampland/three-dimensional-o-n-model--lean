module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Probe
import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Current

/-! # A rotated observable and its derivative use the same wall -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh (Local)
open Stress.Fixed.Construction.Mesh.Grid (Law Input Controlled)
open Displacement
open QFTInfra.LatticeMaximalCorrelation renaming shift → move
open Stress.Fixed.Construction.Mesh
open Displacement renaming central → derivative
open QFTInfra.LatticeMaximalCorrelation (shift_smul shift_sub shift_add shift_zero)
open Stress (direction)
open Stress.Fixed.Construction.Mesh.Root (permuteCell permuteCell_add permuteCell_neg)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin
open StatisticalMechanics.Stiffness.Isotropy (signedPermutation_single)

variable {U : Raw} {i j : Fin 3}

private theorem send_axes (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin 3), π i = 0 ∧ π j = 1 := by
  let a := Equiv.swap i 0
  have ha : a i = 0 := Equiv.swap_apply_left _ _
  have hb : a j ≠ 0 := (a.injective.ne hij.symm).trans_eq ha
  refine ⟨a.trans (Equiv.swap (a j) 1), ?_, Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply,ha]
  exact Equiv.swap_apply_of_ne_of_ne hb.symm (by decide)

private theorem rotate_price (π : Equiv.Perm (Fin 3)) (i : Fin 3)
    (X : Observable) (k : ℕ) :
    prediction (derivative i (fun σ => X (σ ∘ permuteCell (π,fun _ => true)))) k =
      prediction (derivative (π i) X) k := by
  let g : Root.CubeAction := (π,fun _ => true)
  have he (u : Site) (σ : SpinConfiguration 2) :
      moveSpin u (σ ∘ permuteCell g) = moveSpin (permuteCell g u) σ ∘ permuteCell g :=
    funext fun x => congrArg σ (permuteCell_add g u x)
  have ht : permuteCell g (Displacement.step (π i)) = Displacement.step i := by
    have ha : permuteCell g (Displacement.step (π i)) =
        Pi.single i ((direction ∘ (fun _ : Fin 3 => true)) i) := signedPermutation_single _
    exact ha
  refine Eq.trans (congrArg (fun F : Observable => prediction F k) ?_)
    (prediction_signedPermutation (derivative (π i) X) k π (fun _ => true))
  funext σ
  change derivative i (fun τ => X (τ ∘ permuteCell g)) σ =
    derivative (π i) X (σ ∘ permuteCell g)
  simp only [derivative, Pi.smul_apply,Pi.sub_apply,move,Function.comp_apply,he,
    permuteCell_neg,ht]

theorem pair_price (hU : CubicTensor U) (hij : i ≠ j)
    (hs : ∀ σ, (U σ).IsSymm) (k : ℕ) :
    prediction (derivative i (fun σ => U σ i i - U σ j j)) k =
      prediction (derivative 0 (scalar .diagonal U)) k ∧
    prediction (derivative i (fun σ => U σ i j)) k =
      prediction (derivative 0 (scalar .shear U)) k := by
  obtain ⟨π,hi,hj⟩ := send_axes hij
  have hi' := π.symm_apply_eq.mpr hi.symm
  have hj' := π.symm_apply_eq.mpr hj.symm
  have h (p : Part) := rotate_price π i (scalar p U) k
  have he (σ : SpinConfiguration 2) (a b : Fin 3) :
      U (σ ∘ permuteCell (π,fun _ => true)) a b = U σ (π.symm a) (π.symm b) := by
    simpa only [show direction true = 1 from rfl, Int.cast_one, one_mul] using!
      hU σ π (fun _ => true) a b
  constructor
  · simpa only [scalar,contraction_diagonal_polarization,he,hi',hj',hi] using! h .diagonal
  have hf (σ : SpinConfiguration 2) : (U σ i j + U σ j i) / 2 = U σ i j := by
    rw [(hs σ).apply i j]
    ring
  simpa only [scalar,contraction_shear_polarization,he,hi',hj',hi,hf] using! h .shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
