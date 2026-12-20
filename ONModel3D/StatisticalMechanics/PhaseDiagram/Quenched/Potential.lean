module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.FieldConcavity
import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Curvature

/-! The exponent for fixed marks in continuity/quenched.md, lines 5–9
and 97. The linear term in the marked coordinate belongs to the site
potential, leaving a nonnegative field on the other coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open QuantumFieldTheory.SpinField.Critical.Charge (Residual axisSum)
open Set

def potential (V : Fin 3 → ℝ → ℝ) : Option (Fin 3) → ℝ → ℝ
  | none => fun _ => 0
  | some k => V k

theorem continuous_potential (V : Fin 3 → ℝ → ℝ) (hv : ∀ k, Continuous (V k))
    (m : Option (Fin 3)) : Continuous (potential V m) := by
  cases m with
  | none => exact continuous_const
  | some k => exact hv k

theorem concaveOn_potential (V : Fin 3 → ℝ → ℝ)
    (hc : ∀ k, ConcaveOn ℝ (Icc (-1) 1) (V k)) (m : Option (Fin 3)) :
    ConcaveOn ℝ (Icc (-1) 1) (potential V m) := by
  cases m with
  | none => exact concaveOn_const 0 (convex_Icc _ _)
  | some k => exact hc k

variable {N : ℕ+} {T : Type} [Fintype T]

def exponent (i j : Fin N) (s δ x : ℝ) (V : Fin 3 → ℝ → ℝ) (ω : T → Option (Fin 3))
    (η : T → Spin N) : ℝ :=
  ∑ a, (s * (x * (η a).val i + δ * (η a).val j) + potential V (ω a) ((η a).val j))

theorem continuous_exponent (i j : Fin N) (s δ x : ℝ) (V : Fin 3 → ℝ → ℝ)
    (hv : ∀ k, Continuous (V k)) (ω : T → Option (Fin 3)) :
    Continuous (exponent i j s δ x V ω) := by
  have h (a : T) (k : Fin N) : Continuous (fun η : T → Spin N => (η a).val k) :=
    (EuclideanSpace.proj k).continuous.comp (continuous_subtypeVal.comp (continuous_apply a))
  exact continuous_finsetSum _ fun a _ =>
    ((((h a i).const_mul x).add ((h a j).const_mul δ)).const_mul s).add
      ((continuous_potential V hv (ω a)).comp (h a j))

variable [AddCommGroup T] {a b : Fin N} {i j : Residual a b} {β s : ℝ}

theorem concaveOn_exponent (hab : a ≠ b) (hij : i ≠ j) (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (π : Site →+ T) (δ : ℝ) (V : Fin 3 → ℝ → ℝ) (hv : ∀ k, Continuous (V k))
    (hc : ∀ k, ConcaveOn ℝ (Icc (-1) 1) (V k)) (ω : T → Option (Fin 3)) :
    ConcaveOn ℝ (Ioi 0) (fun t => Length.logTilt (torusLaw N β π).toMeasure
      (exponent i.val j.val s δ (Real.sqrt t) V ω)) := by
  let W (u : T) (y : ℝ) := (s * δ) * y + potential V (ω u) y
  have hw (u : T) : Continuous (W u) :=
    (continuous_id'.const_mul (s * δ)).add (continuous_potential V hv (ω u))
  have hcw (u : T) : ConcaveOn ℝ (Icc (-1) 1) (W u) :=
    (Length.concaveOn_linear (s * δ)).add (concaveOn_potential V hc (ω u))
  convert Length.concaveOn_logTilt hab hβ π hij.symm W hw hcw (fun _ => s) (fun _ => hs) using 1
  funext t
  apply congrArg (Length.logTilt _)
  funext η
  rw [exponent, axisSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold W
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
