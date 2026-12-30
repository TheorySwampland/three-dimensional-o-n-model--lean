module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Degrade.Blend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Fourier
import Mathlib.Tactic.Ring

/-! Each output row receives a disjoint group of input rows.
The unused variance in each row is filled by a fresh Gaussian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Degrade

open MeasureTheory Matrix
open Stress.Fixed.Construction.Displacement.Report.Gaussian (fuse fuse_preserving)
open StatisticalMechanics.FixedCenter.Five

variable {I J U E D : Type} [Fintype I] [Fintype J] [Fintype U]
    (ι : I × U ≃ J) (w : J → ℝ)

def spare (i : I) := Real.sqrt (1 - ∑ u, w (ι (i,u)) ^ 2)

def gather (x : J → ℝ) (i : I) := ∑ u, w (ι (i,u)) * x (ι (i,u))

private def rows [DecidableEq I] : Matrix I J ℝ :=
  Matrix.of fun i j => if (ι.symm j).1 = i then w j else 0

private theorem rows_apply [DecidableEq I] (x : J → ℝ) (i : I) :
    (rows ι w *ᵥ x) i = gather ι w x i := by
  change ∑ j, rows ι w i j * x j = _
  rw [← ι.sum_comp,Fintype.sum_prod_type]
  simp only [rows,of_apply,ι.symm_apply_apply,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp [gather]

private theorem rows_product [DecidableEq I] (h : ∀ i, ∑ u, w (ι (i,u)) ^ 2 ≤ 1) :
    rows ι w * (rows ι w)ᵀ + diagonal (spare ι w) * (diagonal (spare ι w))ᵀ = 1 := by
  rw [diagonal_transpose,diagonal_mul_diagonal]
  ext i j
  have he : (rows ι w * (rows ι w)ᵀ) i j = gather ι w (rows ι w j) i :=
    rows_apply ι w _ i
  rw [Matrix.add_apply,he]
  by_cases hij : i = j
  · subst j
    simp only [diagonal_apply_eq,one_apply_eq,gather,rows,of_apply,ι.symm_apply_apply,
      ite_true,← sq,spare,Real.sq_sqrt (sub_nonneg.mpr (h i))]
    ring
  · simp [gather,rows,hij]

theorem noise_rows (h : ∀ i, ∑ u, w (ι (i,u)) ^ 2 ≤ 1) :
    MeasurePreserving (fun z : (J → ℝ) × (I → ℝ) =>
      fun i => gather ι w z.1 i + spare ι w i * z.2 i)
      ((Heat.noise J).prod (Heat.noise I)) (Heat.noise I) := by
  classical
  convert fuse_preserving _ _ (rows_product ι w h) using 1
  funext z i
  simp only [fuse,Pi.add_apply,rows_apply,mulVec_diagonal]
  all_goals rfl

variable [MeasurableSpace E] [MeasurableSpace D] {v : E × D → J → ℝ}
    (hv : ∀ j, Measurable fun a => v a j)
    (h : ∀ a i, ∑ u, v a (ι (i,u)) ^ 2 ≤ 1)

def blend : Blend E J D I where
  run a z i := gather ι (v a) z.1 i + spare ι (v a) i * z.2 i
  measurable := by
    refine Measurable.of_eval fun i => Measurable.add ?_ (Measurable.mul ?_ ?_)
    · exact Finset.measurable_sum _ fun u _ => ((hv _).comp measurable_fst).mul
        ((measurable_pi_apply _).comp measurable_snd.fst)
    · exact (measurable_const.sub (Finset.measurable_sum _ fun u _ =>
        ((hv _).comp measurable_fst).pow_const (2:ℕ))).sqrt
    · exact (measurable_pi_apply _).comp measurable_snd.snd
  noise a := noise_rows ι _ (h a)

theorem sends {F : E → J → ℝ} {G : D → I → ℝ}
    (he : ∀ e d i, gather ι (v (e,d)) (F e) i = G d i) :
    (blend ι hv h).Sends F G := by
  intro e d x y
  funext i
  simp only [blend,Pi.add_apply,← he e d i,gather,mul_add,Finset.sum_add_distrib,add_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Degrade
end
