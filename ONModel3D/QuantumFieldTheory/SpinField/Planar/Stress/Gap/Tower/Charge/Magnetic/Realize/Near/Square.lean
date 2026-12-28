module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Realize.Near.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Consistent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Covariant.Entry
public import Mathlib.Order.Filter.Curry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Iterate

/-!
# The axial mirror norm of the replacement error

The tensor character is the same in each of the three terms of the
square. Accordingly the two diagonal limits cancel the two mixed terms,
including for components odd under the third coordinate reflection.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_vanishing)
open Shell.Visitor (Schedule physical width Compatible)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {m : ℕ} {u t : ℝ} {q : Fin 3 × Fin 3}

namespace Realize.Near

open IntegerCharge.Exponent.Fusion.Weak (iterated)
open Shell (mirror)

def sign (q : Fin 3 × Fin 3) : ℝ := Cubic.factor (Motion.coord 2) q.1 q.2

theorem flipped (z : Spacing → Spacing) (Δ B : ℝ) (k : ℕ) (r : ℕ+) (q : Fin 3 × Fin 3) :
    flip (observed z Δ B k r q) = sign q • observed z Δ B k r q := by
  let g := Motion.coord 2
  have he : cubeMatrix g.1 g.2 * Insertion.pair q * (cubeMatrix g.1 g.2).transpose =
      sign q • Insertion.pair q := Cubic.pair g q.1 q.2
  funext ξ
  rw [flip, ← Motion.coord_index, observed,
    Motion.physical _ _ _ _ _ _ _ (Insertion.pair_symm _), he, Visitor.physical_smul]

theorem axial (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B : ℝ) (k : ℕ) (r : ℕ+) (q : Fin 3 × Fin 3) (u : ℝ) (X : Observable) :
    form ν ⌊u * k⌋₊ X (observed z Δ B k r q) =
      sign q * mixed ν X (observed z Δ B k r q) 0 (site u k) := by
  rw [form_mixed, flipped]
  simp only [mixed, site, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (sign q),
    integral_const_mul]

theorem expand (hν : IsFreeBoundaryState betaChi ν) (z : Spacing → Spacing) (Δ B : ℝ)
    (k : ℕ) (r w : ℕ+) (q : Fin 3 × Fin 3) (u : ℝ) :
    let P := observed z Δ B k r q
    let Q := observed z Δ B k w q
    form ν ⌊u * k⌋₊ (P-Q) (P-Q) = sign q *
      (mixed ν P P 0 (site u k) - 2 * mixed ν Q P 0 (site u k) + mixed ν Q Q 0 (site u k)) := by
  dsimp only
  have hP := observed_bound z Δ B k r q
  have hQ := observed_bound z Δ B k w q
  rw [form_difference hν hP hQ, form_comm hν _ hP hQ, axial, axial, axial]
  ring

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hm : Matched ν z Δ B n R)

include hν hS h ht hn hs hm in
theorem square_limit (hu : 0 < u) (q : Fin 3 × Fin 3) :
    Tendsto (fun p : ℝ × ℕ =>
      let X := observed z Δ B (n p.2) (R p.2) q - packet z Δ B (n p.2) p.1 q
      form ν ⌊u * n p.2⌋₊ X X) ((𝓝[>] (0:ℝ)).curry atTop) (𝓝 0) := by
  let T := fun j => observed z Δ B (n j) (R j) q
  let F := fun t j => packet z Δ B (n j) t q
  let V := standard (Multiple.kernel ν z Δ B) u q
  let L := (𝓝[>] (0:ℝ)).curry (atTop (α := ℕ))
  have h₁ : Tendsto (fun p : ℝ × ℕ => mixed ν (T p.2) (T p.2) 0 (site u (n p.2)))
      L (𝓝 V) :=
    Tendsto.curry (f := fun _ j => mixed ν (T j) (T j) 0 (site u (n j)))
      (.of_forall fun _ => scheduled_limit hν hS h ht hn hs hm hu q)
  have h₂ : Tendsto (fun p : ℝ × ℕ => mixed ν (F p.1 p.2) (T p.2) 0 (site u (n p.2)))
      L (𝓝 V) :=
    iterated (f := fun t j => mixed ν (F t j) (T j) 0 (site u (n j)))
      (cross_width hν hS h ht B hu q) (cross_limit hν hS h ht hn hs hm hu q)
  have h₃ : Tendsto (fun p : ℝ × ℕ => mixed ν (F p.1 p.2) (F p.1 p.2) 0 (site u (n p.2)))
      L (𝓝 V) :=
    iterated (f := fun t j => mixed ν (F t j) (F t j) 0 (site u (n j)))
      (packet_width hν hS h ht B hu q) (packet_limit hν hS h hn B hu q)
  have hz := ((h₁.sub (h₂.const_mul 2)).add h₃).const_mul (sign q)
  rw [show sign q * (V - 2 * V + V) = 0 by ring] at hz
  exact hz.congr fun p => (expand hν z Δ B (n p.2) (R p.2) (width p.1 (mesh (n p.2))) q u).symm

include hν hS h ht hn hs hm in
theorem mirror_limit (hu : 0 < u) (q : Fin 3 × Fin 3) :
    Tendsto (fun p : ℝ × ℕ =>
      mirror ν (observed z Δ B (n p.2) (R p.2) q - packet z Δ B (n p.2) p.1 q)
        ⌊u * n p.2⌋₊) ((𝓝[>] (0:ℝ)).curry atTop) (𝓝 0) := by
  have he := (square_limit hν hS h ht hn hs hm hu q).sqrt
  rw [Real.sqrt_zero] at he
  exact he

end Realize.Near

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic
end
