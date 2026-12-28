module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Face

/-! # Lattice derivatives of the scalar polarizations -/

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

/-- The two scalar measurements used in the root comparison. -/
def scalar (p : Part) (U : Raw) : Observable :=
  fun σ => contraction (polarization p) (U σ)

variable {ν : Law} {U V : Raw} {X Y : Observable} {r l k : ℕ} {B : ℝ}

theorem scalar_smooth (p : Part) (U : Raw) (l : ℕ) :
    scalar p (smooth l U) = Displacement.average (box l) id (scalar p U) := by
  funext σ
  rw [average_apply]
  simp only [scalar, contraction, smooth_apply, move, Function.comp_apply, id_eq]
  rw [Finset.sum_comm (f := fun u i => ∑ j, polarization p i j *
    U (QFTInfra.LatticeMaximalCorrelation.translate u σ) i j)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem scalar_sub (p : Part) (U V : Raw) :
    scalar p (U - V) = scalar p U - scalar p V := by
  funext σ
  simp only [scalar,contraction,Pi.sub_apply,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem central_sub (i : Fin 3) (X Y : Observable) :
    derivative i (X - Y) = derivative i X - derivative i Y := by
  simp only [derivative, shift_sub, smul_sub]
  abel

theorem central_smul (i : Fin 3) (a : ℝ) (X : Observable) :
    derivative i (a • X) = a • derivative i X := by
  rw [derivative,derivative,shift_smul,shift_smul,← smul_sub,smul_comm]

theorem central_bounded (hx : IsBoundedObservable X) (i : Fin 3) :
    IsBoundedObservable (derivative i X) :=
  ((hx.translate _).sub (hx.translate _)).smul _

theorem scalar_bounded (h : ∀ i j, IsBoundedObservable (fun σ => U σ i j)) (p : Part) :
    IsBoundedObservable (scalar p U) :=
  IsBoundedObservable.sum _ (fun i => IsBoundedObservable.sum _
    (fun j => (h i j).smul (polarization p i j)))

theorem Translates.original (h : Translates ν U r B) (i j : Fin 3) :
    Controlled ν r B (fun σ => U σ i j) := by
  have ht := h 0 0 (mem_box_norm.mpr (by simp)) i j
  rwa [QFTInfra.LatticeMaximalCorrelation.shift_zero, add_zero] at ht

theorem Translates.scalar_price (h : Translates ν U r B)
    (hk : r + (l+1) ≤ k) (p : Part) (a : Fin 3) :
    prediction (derivative a (scalar p (smooth l U))) k ≤ 12 * B / (2 * (l:ℝ) + 1) := by
  have hb (i j : Fin 3) := central_bounded (h.average l i j).bounded a
  have hf := h.entry_price hk
  cases p with
  | diagonal =>
    have he : scalar .diagonal (smooth l U) =
        (fun σ => smooth l U σ 0 0) - (fun σ => smooth l U σ 1 1) :=
      funext fun _ => contraction_diagonal_polarization _
    rw [he,central_sub]
    exact ((predict_sub (hb 0 0) (hb 1 1) k).trans
      (add_le_add (hf 0 0 a) (hf 1 1 a))).trans_eq (by ring)
  | shear =>
    have he : scalar .shear (smooth l U) =
        (2:ℝ)⁻¹ • ((fun σ => smooth l U σ 0 1) + (fun σ => smooth l U σ 1 0)) := by
      funext σ
      simp only [scalar,contraction_shear_polarization,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      ring
    have hs (X Y : Observable) : derivative a (X + Y) = derivative a X + derivative a Y := by
      simp only [derivative,shift_add, smul_add, smul_sub]
      abel
    rw [he,central_smul,hs,prediction_smul,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
    refine (mul_le_mul_of_nonneg_left ((prediction_add_le (hb 0 1) (hb 1 0) k).trans
      (add_le_add (hf 0 1 a) (hf 1 0 a))) (by positivity : 0 ≤ (2:ℝ)⁻¹)).trans ?_
    have hB := (h.original 0 0).nonneg
    have hd : 0 < 2 * (l:ℝ) + 1 := by positivity
    field_simp
    linarith only [hB]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
