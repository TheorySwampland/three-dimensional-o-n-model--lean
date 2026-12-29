module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Bounds

/-! A weighted entry bound survives reflection even when a fixed
word lies outside the annulus of a moving pair. All mixed reflected
edges are paid by compact separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

namespace Initial

variable {a : Sheet} {R : Region a} {M : ℝ}

structure Small (Δ M : ℝ) (q : Fin n → Bool) (z : Config 2 n) (d : Fin n → ℝ) : Prop where
  pos : ∀ i, 0 < d i
  le : ∀ i, d i ≤ 1
  bound : ∀ i j, slot Δ q z d i j ≤ 4*M

namespace Small

variable {q : Fin n → Bool} {z : Config 2 n} {d : Fin n → ℝ}

theorem flip (h : Small Δ M q z d) : Small Δ M (fun i => !(q i)) z d := by
  refine ⟨h.pos,h.le,fun i j => ?_⟩
  have hb := h.bound i j
  by_cases he : q i = q j
  · simpa only [slot,he,ite_true] using hb
  have hf : (!(q i)) ≠ (!(q j)) := fun hh =>
    he (by simpa only [Bool.not_not] using congrArg Bool.not hh)
  simpa only [slot,ite_eq_right he,ite_eq_right hf] using hb

private theorem across (h : Small Δ M q z d) {x y : Point 2} (he : edge Δ x y ≤ M)
    (i j : Fin n) : d i * d j * edge Δ x y ≤ M :=
  (mul_le_of_le_one_left (edge_nonneg ..)
    ((mul_le_of_le_one_left (h.pos j).le (h.le i)).trans (h.le j))).trans he

theorem doubled (h : Small Δ M q z d) (hz : Good z) (hM : 1 ≤ M)
    (hc : ∀ i j, edge Δ (inversion (z i)) (z j) ≤ M) :
    ∀ i j, slot Δ (signs q) (Fin.append (inversion ∘ z) z) (reflected d) i j ≤ 4*M := by
  have hm : M ≤ 4*M := by linarith only [hM]
  have hp : ∀ i, 0 ≤ reflected d i := by
    intro i
    rw [reflected]
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact (h.pos i).le
    | right i => rw [Fin.append_right]; exact (h.pos i).le
  intro i j
  cases i using Fin.addCases with
  | left i =>
    cases j using Fin.addCases with
    | left j =>
      simp only [slot,signs,reflected,Fin.append_left,Function.comp_apply,
        edge_inv Δ (hz.2.1 i) (hz.2.1 j)]
      exact h.flip.bound i j
    | right j =>
      refine (slot_le hp _ _ _ _ _).trans ?_
      simp only [reflected,Fin.append_left,Fin.append_right,Function.comp_apply]
      exact (h.across (hc i j) i j).trans hm
  | right i =>
    cases j using Fin.addCases with
    | left j =>
      refine (slot_le hp _ _ _ _ _).trans ?_
      simp only [reflected,Fin.append_left,Fin.append_right,Function.comp_apply]
      rw [edge_comm]
      exact (h.across (hc j i) i j).trans hm
    | right j =>
      simp only [slot,signs,reflected,Fin.append_right]
      exact h.bound i j

end Small

end Initial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
