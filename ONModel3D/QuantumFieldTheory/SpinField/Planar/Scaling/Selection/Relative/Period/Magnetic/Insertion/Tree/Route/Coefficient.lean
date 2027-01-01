module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Tangent
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Scalar differentiation, finite sums and the two constant real template words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route

open Finset Network Network.Flow
open Network.Flow.Mark (Book Leg Space token)
open Network.Flow.Mark.Tree (nodes mem_nodes product branch_induction mem_children)
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open UniqueCFT.Rigidity.Arc (Jet)
open scoped Classical

variable {κ : Type} {n : ℕ}
variable {x y : Words (n+1)} {v d u e : Words n}

namespace Tangent

theorem sub (hx : Tangent x v d) (hy : Tangent y u e) :
    Tangent (x-y) (v-u) (d-e) := by
  intro W V H h
  obtain ⟨hx₁,hx₂⟩ := hx W V H h
  obtain ⟨hy₁,hy₂⟩ := hy W V H h
  simp only [map_sub,← hx₁,← hy₁,← hx₂,← hy₂]
  exact ⟨trivial,by abel⟩

theorem smul (hx : Tangent x v d) {a : Jet ℂ (n+1)} {c f : Jet ℂ n}
    (hc : c = Jet.project n a) (hf : f = Jet.dot n a) :
    Tangent (a • x) (c • v) (f • v + c • d) := by
  intro W V H h
  obtain ⟨hh₁,hh₂⟩ := hx W V H h
  simp only [map_smul,smul_eq_mul,map_add,map_mul,Jet.dot_mul,← hc,← hf,← hh₁,← hh₂]
  exact ⟨trivial,by ring⟩

theorem sum {ι : Type} {I : Finset ι} {a : ι → Words (n+1)} {c f : ι → Words n}
    (h : ∀ i ∈ I, Tangent (a i) (c i) (f i)) :
    Tangent (∑ i ∈ I, a i) (∑ i ∈ I, c i) (∑ i ∈ I, f i) := by
  intro W V H hw
  simp only [map_sum,← sum_add_distrib]
  exact ⟨sum_congr rfl (fun i hi => (h i hi W V H hw).1),
    sum_congr rfl (fun i hi => (h i hi W V H hw).2)⟩

theorem real_word (r : ℝ) (w : Flow.Family) :
    Tangent (n := n) (algebraMap ℝ (Jet ℂ (n+1)) r • Mark.word _ w)
      (algebraMap ℝ (Jet ℂ n) r • Mark.word _ w) 0 := by
  have he : algebraMap ℝ (Jet ℂ n) r = Jet.project n (algebraMap ℝ _ r) :=
    ((Jet.project n).restrictScalars ℝ).commutes r |>.symm
  have h₀ : Jet.dot n (1 : Jet ℂ (n+1)) = 0 := by
    have h := Jet.dot_mul (n := n) (1 : Jet ℂ (n+1)) 1
    rw [one_mul,map_one (Jet.project n),one_mul,mul_one] at h
    exact (add_left_cancel (show Jet.dot n (1 : Jet ℂ (n+1)) + Jet.dot n 1 =
      Jet.dot n 1 + 0 by rw [add_zero]; exact h.symm))
  have hd : (0:Jet ℂ n) = Jet.dot n (algebraMap ℝ (Jet ℂ (n+1)) r) := by
    rw [Algebra.algebraMap_eq_smul_one,
      show Jet.dot n (r • (1:Jet ℂ (n+1))) = r • Jet.dot n 1 from
        map_smul ((Jet.dot n).restrictScalars ℝ) r _,h₀,smul_zero]
  have hw := (word w).smul he hd
  have hz : (0:Jet ℂ n) • Mark.word (Jet ℂ n) w +
      algebraMap ℝ (Jet ℂ n) r • (0:Words n) = 0 :=
    (congrArg₂ (· + ·) (zero_smul (Jet ℂ n) (Mark.word (Jet ℂ n) w))
      (smul_zero (algebraMap ℝ (Jet ℂ n) r))).trans (zero_add _)
  exact Eq.mp (congrArg (Tangent _ _) hz) hw

variable [Fintype κ] (b : Book κ)

theorem front (g : Flow.Sphere) (i : κ) :
    Tangent (n := n) (b.front _ g i) (b.front _ g i) 0 := by
  rw [b.front_eq,b.front_eq]
  simpa only [sum_const_zero] using sum (I := univ)
    (fun i' _ => real_word (n := n) (b.ends.right i i') ((b.ends.inner i').at b.ends.unit g))

theorem rear (g : Flow.Sphere) (i : κ) :
    Tangent (n := n) (b.rear _ g i) (b.rear _ g i) 0 := by
  rw [b.rear_eq,b.rear_eq]
  simpa only [sum_const_zero] using sum (I := univ)
    (fun i' _ => real_word (n := n) (b.ends.left i i') ((b.ends.outer i').at b.ends.unit g))

end Tangent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
