module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Wick
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Wick.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Rigidity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit.Word
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A two-point power majorant controls the growth of all reconstructed words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical Critical.Interaction MeasureTheory NonGaussian NonGaussian.Pairing
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Collision (powerKernel radius_pos)
open Equator.Magnetic (kernel)
open Projection Projection.Entire.Energy.Insertion
open Thermal.Crossing.Coulomb (Chart)

variable {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {Δ A : ℝ}

/-- Each Wick contraction uses a pair of distinct positions, so its upper bound survives the ordered sum. -/
theorem ordered_bound (hm : Reconstructs Q M W) (hw : WordBound Q) (hlo : 1/2 < Δ)
    (hA : 0 < A) (hpair : ∀ x y : Point 2, x ≠ y → kernel Q 2 ![0,0] ![x,y] ≤ A * powerKernel Δ x y) :
    ∃ C > (0:ℝ), ∀ (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n) (h : ℝ),
      0 < h → (∀ i j, i < j → ((j.val - i.val : ℕ) : ℝ) * h ≤ x j 0 - x i 0) →
      |kernel Q n l x| ≤ (C * h ^ (-Δ)) ^ n := by
  have hs := (intrinsic hm).1
  obtain ⟨C,hC,hbound⟩ := Wick.power_bound hlo
  refine ⟨Real.sqrt A * C,mul_pos (Real.sqrt_pos.mpr hA) hC,?_⟩
  intro n l x h hh hx
  have hi := Wick.injective hh hx
  obtain ⟨hn,hu⟩ := Thermal.Crossing.word_wick hm.1 hs hw l x hi
  let B := sameColor l (fun i j => kernel Q 2 ![0,0] ![x i,x j])
  let D := sameColor l (fun i j => powerKernel Δ (x i) (x j))
  have hcover (i j : Fin n) (hij : i ≠ j) : 0 ≤ B i j ∧ B i j ≤ (Real.sqrt A)^2 * D i j := by
    by_cases he : l i = l j
    · have hne := hi.ne hij
      have hp := (Thermal.Crossing.word_wick (n := 2) hm.1 hs hw ![0,0] ![x i,x j]
        (Matrix.injective_pair_iff_ne.mpr hne)).1
      simp only [B,D,sameColor,he,ite_true,Real.sq_sqrt hA.le]
      exact ⟨hp,hpair _ _ hne⟩
    simp [B,D,sameColor,he]
  have hW := (Reading.wick_cover hcover Finset.univ).2
  rw [Finset.card_univ,Fintype.card_fin] at hW
  calc
    |kernel Q n l x| ≤ pairSum B Finset.univ := (abs_of_nonneg hn).trans_le hu
    _ ≤ (Real.sqrt A)^n * pairSum D Finset.univ := hW
    _ ≤ (Real.sqrt A)^n * (C * h ^ (-Δ)) ^ n :=
      mul_le_mul_of_nonneg_left (hbound n l x h hh hx) (pow_nonneg (Real.sqrt_nonneg _) _)
    _ = _ := by rw [← mul_pow,mul_assoc]

theorem growth_of_pair (hm : Reconstructs Q M W) (hw : WordBound Q) (hc : Chart (kernel Q))
    (hlo : 1/2 < Δ) (hhi : Δ < 3/4) (hA : 0 < A)
    (hpair : ∀ x y : Point 2, x ≠ y → kernel Q 2 ![0,0] ![x,y] ≤ A * powerKernel Δ x y) :
    Entire.Growth W (Gevrey.windows (5/4)) :=
  growth_of_wick_bound hm hc hhi (ordered_bound hm hw hlo hA hpair)

/-- The critical supporting power supplies the two-point majorant in the actual probe unit. -/
theorem growth_of_support {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {q : ℝ} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hm : Reconstructs Q M W)
    (hlo : 1 < q) (hhi : q < 3/2) (hy : 0 < line Q 1)
    (hmajor : ∀ r > (0:ℝ), line Q r ≤ line Q 1 * r ^ (-q)) :
    Entire.Growth W (Gevrey.windows (5/4)) := by
  apply growth_of_pair hm (Thermal.Bond.cluster_wick hν hS hp hQ) (joint_chart hν hS hp hQ)
    (Δ := q/2) (by linarith only [hlo]) (by linarith only [hhi]) hy
  intro x y hxy
  rw [Rigid.radial hν hS hp hQ hxy]
  simpa only [powerKernel,show -2*(q/2) = -q by ring] using
    hmajor _ (radius_pos (sub_ne_zero.mpr hxy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
