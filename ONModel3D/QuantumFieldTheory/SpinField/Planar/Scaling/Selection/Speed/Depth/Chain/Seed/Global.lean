module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Contract
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested

/-! The local square bound for two seed sensors controls their mean
distance at the origin in the full free state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical MeasureTheory NonGaussian StatisticalMechanics
open Recovery.Layer.Match Recovery.Letter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root.Block (tile center width mem_move_box)
open Thermal.Exclusion.Wall.Prediction (Pin)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A : Type} [Fintype A]
    {l : ℕ} {P Q : Sensor A 0 l} {H d : ℝ}

theorem global_le (hν : IsFreeBoundaryState betaChi ν) (hH : 0 < H) (hp : Pin H)
    (hd0 : 0 ≤ d) (hd : Chain.square P Q ≤ d^2) :
    (∫ σ, P.distance Q 0 σ ∂ν.toMeasure) ≤ Real.sqrt H * d := by
  let F : Observable := P.distance Q 0
  let G : Observable := fun σ => F σ ^ 2
  let r := reference l
  have hr : 0 < r := by unfold r reference width; omega
  have hl : l ≤ r := by unfold r reference width; omega
  have htest := P.distance_test Q 0
  have hF : IsBoundedObservable F := ⟨htest.1, 2, htest.2⟩
  have hG : IsBoundedObservable G := by simpa only [G, pow_two] using hF.mul hF
  have htile : tile 0 l 0 = box l := by
    ext x
    rw [tile, center, smul_zero, zero_add, mem_move_box, sub_zero, ← mem_box_norm]
  have hdep : DependsOn G (box r : Set Site) := by
    intro σ τ h
    have he : Set.EqOn σ τ (tile 0 l 0 : Set Site) := by
      rw [htile]
      exact fun x hx => h x (Cut.box_subset hl hx)
    apply congrArg (fun z : ℝ => z^2)
    unfold F Sensor.distance
    exact Finset.sum_congr rfl fun a _ =>
      congrArg abs (congrArg₂ (· - ·) (P.support 0 a he) (Q.support 0 a he))
  have hx : Apart (fun _ : Fin 1 => 0) r := fun i j h => (h (Subsingleton.elim i j)).elim
  have hb := (WallGate.wall_bound hν hH hr (hp r hr) hx).estimate hν hr hx
    (X := fun _ => G) (fun _ => hG) (fun _ => hdep)
  have hz (σ : SpinConfiguration 2) : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
    funext x
    simp [QFTInfra.Lattice.MaximalCorrelation.translate]
  have hνG : (∫ σ, G σ ∂ν.toMeasure) ≤ H * prediction G r := by
    have he := (le_abs_self _).trans hb
    simpa only [boxWord, Fin.prod_univ_one, hz, pow_one] using he
  have hpred := prediction_le_integral hr hG.1 (hG.integrable (freeCube r))
  have ha (σ : SpinConfiguration 2) : |G σ| = G σ := abs_of_nonneg (sq_nonneg _)
  simp only [ha] at hpred
  have hsq : (∫ σ, G σ ∂ν.toMeasure) ≤ H * d^2 :=
    hνG.trans (mul_le_mul_of_nonneg_left (hpred.trans hd) hH.le)
  have hm : MemLp F 2 ν.toMeasure := MemLp.of_bound htest.1.aestronglyMeasurable 2
    (.of_forall fun σ => by simpa only [Real.norm_eq_abs, F] using htest.2 σ)
  calc
    _ ≤ Real.sqrt (H * d^2) := Real.le_sqrt_of_sq_le ((Stiffness.Stem.sq_integral_le hm).trans hsq)
    _ = Real.sqrt H * d := by rw [Real.sqrt_mul hH.le, Real.sqrt_sq hd0]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
end
