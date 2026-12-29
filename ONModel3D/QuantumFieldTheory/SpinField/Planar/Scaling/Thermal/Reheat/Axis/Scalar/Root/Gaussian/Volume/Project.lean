module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Permute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Tensor
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Tensor
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Project
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! Internal averaging contracts the finite free prediction of a
local scalar. The two spatial projections then give the tensor bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume

open Critical MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Contact (project_continuous project_depends)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

local notation "Ω" => SpinConfiguration 2

private theorem project_internalAverage (b : Length.Band) (D : Finset Site)
    {W : Observable} (hw : Continuous W) :
    Contact.project b D (internalAverage W) = internalAverage (Contact.project b D W) := by
  funext σ
  change (∫ τ, internalAverage W τ ∂(updateLaw b D σ).toMeasure) =
    internalAverage (Contact.project b D W) σ
  rw [integral_internalAverage (.of_continuous hw)]
  refine integral_congr_ae (.of_forall fun g => ?_)
  let O := spinAction g
  change (∫ τ, W (rotateConfig O τ) ∂(updateLaw b D σ).toMeasure) =
    Contact.project b D W (rotateConfig O σ)
  rw [Contact.project,← rotate_updateLaw O b D σ,rotateLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig O).measurable.aemeasurable hw.aestronglyMeasurable]

theorem prediction_internalAverage_le (b : Length.Band) {n : ℕ} (hn : 1 ≤ n)
    {W : Observable} (hw : Continuous W) (hs : DependsOn W (box (n-1) : Set Site)) :
    prediction b (internalAverage W) n ≤ prediction b W n := by
  let D := box (n-1)
  let G := Contact.project b D W
  have hG : Continuous G := project_continuous b D hw
  have hsub : neighborhood D ⊆ box (4*n) :=
    (Activation.neighborhood_box _).trans (Cut.box_subset (by omega))
  have hdep : DependsOn G (box (4*n) : Set Site) :=
    (project_depends b D hw hs).mono (Finset.coe_subset.mpr hsub)
  have h := (internal_moment b (box (4*n)) (p := 1) (by norm_num) hG hdep).2
  simp only [Nat.cast_one] at h
  unfold prediction
  rw [project_internalAverage b D hw]
  rw [lpNorm_one_eq_integral_norm (Gaussian.continuous_internal hG).aestronglyMeasurable,
    lpNorm_one_eq_integral_norm hG.aestronglyMeasurable] at h
  simpa only [Real.norm_eq_abs,cube] using h

private theorem lift_prediction (b : Length.Band) {n : ℕ} (hn : 1 ≤ n)
    {W : Observable} (hw : Continuous W) (hs : DependsOn W (box (n-1) : Set Site))
    {B : ℝ} (h : prediction b W n ≤ B) (c : Part) (i t : Fin 3) :
    prediction b (fun σ => Grid.lift c W σ i t) n ≤ 48 * B := by
  let Y (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (σ : Ω) :=
    internalAverage W (σ ∘ signedPermutation π (Stress.direction ∘ s))
  let a (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :=
    (cubeMatrix π s * polarization c * (cubeMatrix π s).transpose) i t
  let F (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : Observable := a π s • Y π s
  have hI := Gaussian.continuous_internal hw
  have hB := (prediction_nonneg b W n).trans h
  have hc (π s) : Continuous (F π s) :=
    (hI.comp (continuous_pi fun x => continuous_apply
      (signedPermutation π (Stress.direction ∘ s) x))).const_smul _
  have hF (π s) : prediction b (F π s) n ≤ B := by
    dsimp only [F,Y]
    rw [prediction_smul,prediction_signedPermutation b hI]
    exact (mul_le_mul_of_nonneg_left ((prediction_internalAverage_le b hn hw hs).trans h)
      (abs_nonneg _)).trans (mul_le_of_le_one_left hB (Grid.entry_bound c π s i t))
  have hinner (π) : prediction b (∑ s, F π s) n ≤ 8 * B := by
    refine (prediction_sum_le b n Finset.univ (fun s _ => hc π s)).trans
      ((Finset.sum_le_sum fun s _ => hF π s).trans_eq ?_)
    norm_num [Fintype.card_fun]
  have hcont (π) : Continuous (∑ s, F π s) := by
    rw [show (∑ s, F π s) = (fun σ => ∑ s, F π s σ) by
      funext σ
      rw [Finset.sum_apply]]
    exact continuous_finsetSum _ fun s _ => hc π s
  have hout : prediction b (∑ π, ∑ s, F π s) n ≤ 48 * B := by
    refine (prediction_sum_le b n Finset.univ (fun π _ => hcont π)).trans
      ((Finset.sum_le_sum fun π _ => hinner π).trans_eq ?_)
    norm_num [Fintype.card_perm,Nat.factorial,← mul_assoc]
  have he : (fun σ => Grid.lift c W σ i t) = projectCoefficient c • (∑ π, ∑ s, F π s) := by
    funext σ
    simp only [Grid.lift,cubicAverage,Matrix.smul_apply,Matrix.sum_apply,Pi.smul_apply,
      smul_eq_mul,Finset.sum_apply]
    apply congrArg (projectCoefficient c * ·)
    exact Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun s _ => mul_comm (Y π s σ) (a π s)
  rw [he,prediction_smul]
  exact (mul_le_mul_of_nonneg_left hout (abs_nonneg _)).trans
    (mul_le_of_le_one_left (by positivity) (Grid.coeff_bound c))

private theorem lift_sub (c : Part) {X Y : Observable} (hx : Continuous X) (hy : Continuous Y)
    (σ : Ω) (i t : Fin 3) :
    Grid.lift c (X-Y) σ i t = Grid.lift c X σ i t - Grid.lift c Y σ i t := by
  have ha := internalAverage_linear (.of_continuous hx) (.of_continuous hy) 1 (-1)
  simp only [one_smul,neg_one_smul,← sub_eq_add_neg] at ha
  simp only [Grid.lift,cubicAverage,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,ha,Pi.sub_apply,
    sub_mul,Finset.sum_sub_distrib,mul_sub]

theorem tensor_prediction (b : Length.Band) {n : ℕ} (hn : 1 ≤ n) {X Y : Part → Observable}
    (hx : ∀ p, Continuous (X p) ∧ DependsOn (X p) (box (n-1) : Set Site))
    (hy : ∀ p, Continuous (Y p) ∧ DependsOn (Y p) (box (n-1) : Set Site))
    {B : ℝ} (h : ∀ p, prediction b (X p - Y p) n ≤ B) (i t : Fin 3) :
    prediction b ((fun σ => Grid.tensor X σ i t) - (fun σ => Grid.tensor Y σ i t)) n ≤ 96 * B := by
  let W (c : Part) := X c - Y c
  have hW (c : Part) : Continuous (W c) ∧ DependsOn (W c) (box (n-1) : Set Site) :=
    ⟨(hx c).1.sub (hy c).1,fun _ _ hz => congrArg₂ (· - ·) ((hx c).2 hz) ((hy c).2 hz)⟩
  have he : ((fun σ => Grid.tensor X σ i t) - (fun σ => Grid.tensor Y σ i t)) =
      (fun σ => Grid.lift .diagonal (W .diagonal) σ i t) +
      (fun σ => Grid.lift .shear (W .shear) σ i t) := by
    funext σ
    simp only [Pi.sub_apply,Pi.add_apply,Grid.tensor,Matrix.add_apply,W,lift_sub _ (hx _).1 (hy _).1]
    ring
  rw [he]
  refine (prediction_add_le b n (Gaussian.lift_test (hW _).1 (hW _).2 _ i t).continuous
    (Gaussian.lift_test (hW _).1 (hW _).2 _ i t).continuous).trans ?_
  exact (add_le_add (lift_prediction b hn (hW _).1 (hW _).2 (h _) .diagonal i t)
    (lift_prediction b hn (hW _).1 (hW _).2 (h _) .shear i t)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume
