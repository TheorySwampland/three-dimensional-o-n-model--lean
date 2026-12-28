module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Local.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Local.Raw

/-! A local observable tested against two cell-averaged magnetic windows.
The tensor root and the two spin centers are kept at the same lattice
spacing in each term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Local

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open ContactGrid QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian
open Metric


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {X : Observable} {K : Set (Point 2)} {u : Test}

def packet (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (b : Spacing) (X : Observable) (x : Site) (u : Test) (r : ℝ) : ℝ :=
  ∫ σ, X (QFTInfra.Lattice.MaximalCorrelation.translate x σ) *
    Smoothing.pair z b u.left u.right u.compact_left u.compact_right r σ ∂ν.toMeasure

theorem packet_eq (hν : IsFreeBoundaryState betaChi ν) (hi : Integrable X ν.toMeasure)
    (z : Spacing → Spacing) (b : Spacing) (x : Site) (u : Test) (r : ℝ) :
    packet ν z b X x u r =
      ∑ y ∈ sites b u.left u.compact_left r,
        ∑ t ∈ sites b u.right u.compact_right r,
        (coeff b u.left u.compact_left r y * coeff b u.right u.compact_right r t) *
          wordAt ν z b (fun _ => 0) X ![x, y, t] := by
  let T (y t : Site) (σ : SpinConfiguration 2) :=
    X (QFTInfra.Lattice.MaximalCorrelation.translate x σ) *
      spinWord z b (fun _ => 0) (Fin.tail ![x,y,t]) σ
  let U := sites b u.left u.compact_left r
  let V := sites b u.right u.compact_right r
  let a (y t : Site) := coeff b u.left u.compact_left r y * coeff b u.right u.compact_right r t
  have hs (y t : Site) : Integrable (fun σ => a y t * T y t σ) ν.toMeasure :=
    (integrable_word hν hi z b (fun _ => 0) ![x,y,t]).const_mul _
  have he (σ : SpinConfiguration 2) : X (QFTInfra.Lattice.MaximalCorrelation.translate x σ) *
      Smoothing.pair z b u.left u.right u.compact_left u.compact_right r σ =
        ∑ y ∈ U, ∑ t ∈ V, a y t * T y t σ := by
    simp only [Smoothing.pair, read_eq, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun t _ => ?_
    simp only [a, T, spinWord, Fin.prod_univ_two, Fin.tail,
      show ![x,y,t] (Fin.succ 0) = y from rfl, show ![x,y,t] (Fin.succ 1) = t from rfl]
    generalize X (QFTInfra.Lattice.MaximalCorrelation.translate x σ) = A
    let B := (z b).val * (σ y).val 0
    let C := (z b).val * (σ t).val 0
    let D := coeff b u.left u.compact_left r y
    let E := coeff b u.right u.compact_right r t
    change A * (D * B * (E * C)) = D * E * (A * (B * C))
    ring
  simp only [packet, he]
  rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ fun t _ => hs y t)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ (fun t _ => hs y t)]
  simp only [integral_const_mul]
  rfl

theorem packet_bound (hν : IsFreeBoundaryState betaChi ν) (hi : Integrable X ν.toMeasure)
    (z : Spacing → Spacing) (b : Spacing) (x : Site) (u : Test) (r : ℝ)
    {D : ℝ} (hw : ∀ y ∈ sites b u.left u.compact_left r,
      ∀ t ∈ sites b u.right u.compact_right r, |wordAt ν z b (fun _ => 0) X ![x,y,t]| ≤ D) :
    |packet ν z b X x u r| ≤
      (∑ y ∈ sites b u.left u.compact_left r, |coeff b u.left u.compact_left r y|) *
      (∑ t ∈ sites b u.right u.compact_right r, |coeff b u.right u.compact_right r t|) * D := by
  rw [packet_eq hν hi, Finset.sum_mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hw y hy t ht) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Local
end
