module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Interpolation
public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Reading
public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Local
import Mathlib.Tactic.Ring

/-! The exact samples in prism/sampling.md, lines 18–32, for the
ordinary free cube. The two half-integers adjacent to zero are the
edges at heights 0 and -1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {S B : Finset Site} {β : ℝ}

open Sampling LayerChain

def cubeSecant (N : ℕ+) (hβ : 0 ≤ β) (k : Fin 3) (L r : ℕ) : ℝ :=
  (spin N (face k L) hβ).secant L r

theorem cube_strip (hβ : 0 ≤ β) (k : Fin 3) {L r : ℕ}
    (hr : 0 < r) (hrL : r < L) (hS : S ⊆ face k L)
    (a d : C(Pattern N S,ℝ)) (τ : SpinConfiguration N) {C : ℝ}
    (hC : 4 * windowBound β a d ≤ C) :
    ∃ f : ℂ → ℂ, (0 ≤ cubeSecant N hβ k L r ∧
      (∀ z : ℂ, |z.re| ≤ r → DifferentiableAt ℂ f z) ∧
      (∀ z : ℂ, |z.re| ≤ r → ‖f z‖ ≤ C * Real.exp (cubeSecant N hβ k L r * |z.re|))) ∧
      ∀ j < r / 2,
        f (halfIndex j) = reading (volumeLaw β (box L) 0 τ) k (insertion β a d) j ∧
        f (-(halfIndex j : ℂ)) =
          reading (volumeLaw β (box L) 0 τ) k (insertion β a d) (-(j : ℤ) - 1) := by
  obtain ⟨f,hd,hb,hi⟩ := (dominated_insertion hS hβ a d).interpolate hr hrL
  refine ⟨f,⟨(spin N (face k L) hβ).secant_nonneg hr hrL,hd,
    fun z hz => (hb z hz).trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)⟩,?_⟩
  intro j hj
  have hx : (L : ℂ) - 1/2 + (halfIndex j : ℂ) = ((L+j : ℕ) : ℂ) := by
    unfold halfIndex
    push_cast
    ring
  have hy : (L : ℂ) - 1/2 - (halfIndex j : ℂ) = ((L-(j+1) : ℕ) : ℂ) := by
    rw [Nat.cast_sub (show j+1 ≤ L by omega)]
    unfold halfIndex
    push_cast
    ring
  have he {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (heq : m+1+n = 2*L) (z : ℂ)
      (hu : (L : ℂ) - 1/2 + z = m) (hv : (L : ℂ) - 1/2 - z = n) :
      f z = reading (volumeLaw β (box L) 0 τ) k (insertion β a d) ((m:ℤ)-L) := by
    rw [hi m n hm hn heq z hu hv,edge_eq_readTest hβ k hS _ τ heq]
    rfl
  constructor
  · simpa only [Nat.cast_add,add_sub_cancel_left] using
      he (m := L+j) (n := L-(j+1)) (by omega) (by omega) (by omega) _ hx hy
  · have hu := he (m := L-(j+1)) (n := L+j) (by omega) (by omega) (by omega)
      (-(halfIndex j : ℂ)) (by rw [← sub_eq_add_neg]; exact hy) (by rw [sub_neg_eq_add]; exact hx)
    rwa [show (((L-(j+1) : ℕ) : ℤ)-L) = -(j:ℤ)-1 by omega] at hu

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum
end
