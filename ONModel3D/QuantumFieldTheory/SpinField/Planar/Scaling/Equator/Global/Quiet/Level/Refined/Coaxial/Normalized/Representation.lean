module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Normalized.Correction
import Mathlib.Tactic.Positivity

/-! The same data record describes either of the two original
support equations, with the common main term written separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
namespace Normalized

open Metric Real Set Biarc
open Bow.Fan (Chart Steady Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact Rigid value residual Factor)
open scoped RealInnerProductSpace

variable {E θ a ε δ η r s b b₁ b₂ U u c h C β : ℝ} {x : Space}
    {g : Chart} {P : ℝ → ℂ} {Q : ℝ → Rigid} {t v m n k l : ℝ → ℝ}

variable {α γ : ℝ}
variable {f f' : Space → ℝ → ℝ}

structure Represents (E θ a ε b : ℝ) (g : Chart) (Q : ℝ → Rigid)
    (k : ℝ → ℝ) (f : Space → ℝ → ℝ) : Prop where
  lower : ∀ r ∈ widths, 1/E ≤ k r
  rate : Tight E k
  small : ∀ x : Space, Tight (ε*errorSize a x) (f x)
  exact_eq : ∀ r ∈ widths, ∀ z : ℂ, let x := physical θ Q r z;
    k r * (pitch a (radialSize θ g r)*gap a x + f x r - x 2) =
      Stack.Portal.residual (orbit (θ,r)) g r b z

theorem represents {j : ℝ} (hE : 1 ≤ E) (ha : a ∈ Ioc (0:ℝ) 1)
    (he : 0 < ε) (hj : |j| = a) (h : Factor E θ a g b j Q t m)
    (ht : Tight (ε*a) (fun r => t r - pitch a (radialSize θ g r)))
    (hm : Tight (ε*a) m) :
    ∃ k f, Represents E θ a ε b g Q k f := by
  obtain ⟨k,hk,hl,hr⟩ := h
  have := zero_lt_one.trans_le hE
  refine ⟨k,correction θ a j g t m,fun r h => (hk r h).1,⟨?_,hl⟩,
    correction_tight hj ha he ht hm,?_⟩
  · intro r h
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) (hk r h).1)]
    exact (hk r h).2
  intro r h z
  dsimp only
  rw [← correction_eq]
  exact hr r h z

theorem Represents.close (hE : 1 ≤ E) (ht : θ ∈ belt) (hw : Wide θ g)
    (ha : a ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (p : Represents E θ a ε b₁ g Q k f)
    (p' : Represents E θ a ε b₂ g Q l f') (hr : r ∈ widths) :
    |k r-l r| ≤ 8000*E^2*ε :=
  difference hE ht hw ha he p.small p'.small p.rate p'.rate p.exact_eq p'.exact_eq hr

end Normalized
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
