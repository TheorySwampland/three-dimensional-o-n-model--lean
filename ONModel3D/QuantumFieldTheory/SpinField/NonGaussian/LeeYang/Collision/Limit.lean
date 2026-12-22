module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision.Pair

/-! Pass the two repeat estimates through coefficientwise limits. All sample sizes here are fixed before a graph or a polynomial approximation is enlarged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision

open Polynomial Filter
open scoped Topology
variable {I : Type} [DecidableEq I] {w : I → ℝ} {S : Finset I} {i : I} {k n : ℕ}

def variance (D : ℕ → ℝ) := D 1 ^ 2 - D 2

theorem variance_draw (w : I → ℝ) (S : Finset I) : variance (draw w S) = square w S :=
  (square_eq w S).symm

theorem closed {c : ℕ → ℝ} (hc : c ∈ splitClosure) {f g : (ℕ → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ (k : ℕ) (w : Fin k → ℝ), 0 ≤ w → f (draw w Finset.univ) ≤ g (draw w Finset.univ)) :
    f (paired c) ≤ g (paired c) := by
  have he : Continuous paired := continuous_pi paired_cont
  refine closure_minimal (t := {z | f (paired z) ≤ g (paired z)}) ?_
    (isClosed_le (hf.comp he) (hg.comp he)) hc
  rintro _ ⟨p,hp,h₀,rfl⟩
  obtain ⟨k,w,hw,hd⟩ := represents hp h₀
  exact (show f (paired p.coeff) ≤ g (paired p.coeff) by rw [hd]; exact h _ w hw)

variable {c : ℕ → ℝ}

theorem upper (hc : c ∈ splitClosure) (n : ℕ) :
    let D := paired c
    2*(D 1^(n+2) - D (n+2)) ≤ ((n:ℝ)+2)*((n:ℝ)+1)*variance D*D 1^n := by
  refine closed hc (f := fun D => 2*(D 1^(n+2)-D (n+2)))
    (g := fun D => ((n:ℝ)+2)*((n:ℝ)+1)*variance D*D 1^n)
    (by fun_prop) (by unfold variance; fun_prop) ?_
  intro k w hw
  rw [variance_draw,one]
  exact loss_le hw _ _

theorem lower (hc : c ∈ splitClosure) (n : ℕ) :
    let D := paired c
    (n:ℝ)*(n-1)*variance D*D n ≤
      2*D 1*(D 1 + (n:ℝ)*Real.sqrt (variance D))*(D 1^n-D n) := by
  refine closed hc (f := fun D => (n:ℝ)*(n-1)*variance D*D n)
    (g := fun D => 2*D 1*(D 1 + (n:ℝ)*Real.sqrt (variance D))*(D 1^n-D n))
    (by unfold variance; fun_prop) (by unfold variance; fun_prop) ?_
  intro k w hw
  rw [variance_draw,one]
  exact loss_ge hw _ _

theorem le_power (hc : c ∈ splitClosure) (n : ℕ) :
    paired c n ≤ paired c 1 ^ n := by
  refine closed hc (f := fun D => D n) (g := fun D => D 1 ^ n)
    (by fun_prop) (by fun_prop) ?_
  intro k w hw
  rw [one]
  exact draw_le hw _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision
end
