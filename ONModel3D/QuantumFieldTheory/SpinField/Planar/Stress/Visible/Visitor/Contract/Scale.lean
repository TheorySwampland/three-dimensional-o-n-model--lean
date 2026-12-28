module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Contract.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Linear

/-!
# Removing the unit-shell normalization one layer at a time
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Sphere (Reading planePair planeMirror planeNorm)
open Insertion (pair pair_symm)
open Shell.Visitor (labels points)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ}
    {V : Local c n} {Δ p B ρ ε : ℝ}
    {m : ℕ} {y : Config 2 m} {x : Point 2} {F : Reading}

variable {k d : ℕ} {r t : ℝ} {X : Config 2 k} {w : Fin k → ℝ}

def normalized (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (Δ B : ℝ) : Split :=
  fun bs ρ w u m l y => ρ ^ (4 * bs.length) * split G c Δ B bs ρ w u m l y

theorem flux_eq (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (Δ B : ℝ)
    (bs : List (Point 2)) (ρ : ℝ) (w : Fin bs.length → ℝ) (l : Fin m → Fin 2) :
    flux (split G c Δ B) bs ρ w m l =
      fun y => ∫ u in shell bs.length, normalized G c Δ B bs ρ w u m l y := by
  funext y
  rw [flux, ← integral_const_mul]
  rfl

theorem coefficient_scale (Δ B h a : ℝ) (A : Tensor) (i : Index) :
    Insertion.Radial.coefficient Δ B h (a • A) i =
      a * Insertion.Radial.coefficient Δ B h A i := by
  simp only [Insertion.Radial.coefficient,weight_smul]
  ring

theorem split_scale (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (Δ B a : ℝ)
    (ξ : Fin k → Tensor) (X : Config 2 k) (w : Fin k → ℝ)
    (l : Fin m → Fin 2) (y : Config 2 m) :
    Compact.split G c Δ B k (a • ξ) X w m l y =
      a ^ k * Compact.split G c Δ B k ξ X w m l y := by
  induction k generalizing m with
  | zero => simp only [Compact.split,pow_zero,one_mul]
  | succ k ih =>
    have he : Fin.tail (a • ξ) = a • Fin.tail ξ := by rfl
    simp only [Compact.split, he, Pi.smul_apply, coefficient_scale, ih, Finset.mul_sum, pow_succ]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem sites_tail (ρ : ℝ) (u : Config 2 (k+1)) :
    Fin.tail (sites ρ u) = sites (ρ/4) (Fin.tail u) := by
  funext i
  change (scale (i.val+1)*ρ) • u i.succ = (scale i.val * (ρ/4)) • u i.succ
  rw [scale_succ,div_mul_eq_mul_div, mul_div_assoc]

theorem polarization_tail (b : Point 2) (bs : List (Point 2)) (u : Config 2 (bs.length+1)) :
    Fin.tail (polarization (b::bs) u) = ((1:ℝ)/4)^4 • polarization bs (Fin.tail u) := by
  funext i
  change scale (i.val+1)^4 • strain (field (bs.get i)) (u i.succ) =
    ((1:ℝ)/4)^4 • (scale i.val ^ 4 • strain (field (bs.get i)) (u i.succ))
  rw [scale_succ,smul_smul]
  congr 1
  ring

theorem normalized_step (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (Δ B : ℝ)
    (b : Point 2) (bs : List (Point 2)) (ρ t : ℝ)
    (w : Fin bs.length → ℝ) (u : Config 2 (bs.length+1)) (l : Fin m → Fin 2) (y : Config 2 m) :
    normalized G c Δ B (b::bs) ρ (Fin.cons t w) u m l y =
      ∑ i : Index, ((ρ/64)^4 * Insertion.Radial.coefficient Δ B (Real.sqrt 2*t)
        (strain (field b) (u 0)) i) *
          normalized G c Δ B bs (ρ/4) w (Fin.tail u) (m+2) (labels l i)
            (points t ((ρ/64) • u 0,y) i) := by
  have h₀ : sites ρ u 0 = (ρ/64) • u 0 := by
    simp only [sites,Fin.val_zero,scale,pow_zero,one_div,inv_mul_eq_div]
  have h₁ : polarization (b::bs) u 0 = ((1:ℝ)/64)^4 • strain (field b) (u 0) := by
    simp [polarization,scale]
  simp only [normalized,split,List.length_cons,Compact.split,Fin.cons_zero,
    Fin.tail_cons,h₀,h₁,sites_tail,polarization_tail,coefficient_scale,
    split_scale,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.mul_succ,pow_add,← pow_mul (1/4:ℝ) 4 bs.length,
    show ρ/4 = ρ * (1/4) by ring,mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
