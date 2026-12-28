module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Conjugate.Motion
import Mathlib.Tactic.Module

/-! The same infinitesimal displacement for any finite magnetic
word. Each primary weight contributes once to the product rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Stress.Geometry Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace Insertion.Radial
namespace Conjugate

open WardFlux.Chart (den move)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {u : Point 2} {j : Fin 3}
    {m n : ℕ} {x : Config 2 n} {y : Config 2 m}

def speed (j : Fin 3) (t : ℝ) (x : Config 2 n) : Config 2 n :=
  (1 + t ^ 2) • x - t • (translation n j + special x j)

def track (j : Fin 3) (t : ℝ) (x : Config 2 n) (s : ℝ) : Config 2 n :=
  x + s • speed j t x

def scalar (Δ : ℝ) (j : Fin 3) (t : ℝ) (x : Config 2 n) : ℝ :=
  (1 + t ^ 2) * (n * Δ) - t * specialCoefficient Δ x j

@[simp] theorem track_zero (j : Fin 3) (t : ℝ) (x : Config 2 n) :
    track j t x 0 = x := by simp [track]

theorem track_entry (j : Fin 3) (t : ℝ) (x : Config 2 n) (s : ℝ) (k : Fin n) :
    track j t x s k = path j t (x k) s := rfl

theorem track_deriv (j : Fin 3) (t : ℝ) (x : Config 2 n) :
    HasDerivAt (track j t x) (speed j t x) 0 := ray_deriv _ _

theorem track_shift (ht : 0 < stretch t) (hx : Good x) (j : Fin 3) :
    HasDerivAt (fun s => shift j t ∘ track j t x s) (stretch t • (shift j t ∘ x)) 0 :=
  hasDerivAt_pi.mpr fun k => path_shift (den_pos ht (hx.2.2 k) j)

theorem track_valid (hx : Good x) (ha : Avoids j t x) :
    ∀ᶠ s in 𝓝 0, Good (track j t x s) ∧ Avoids j t (track j t x s) := by
  have h := (track_deriv j t x).continuousAt.tendsto
  rw [track_zero] at h
  refine (h.eventually hx.eventually).and ?_
  exact eventually_all.mpr fun k =>
    ((continuous_apply k).tendsto x |>.comp h).eventually (eventually_ne_nhds (ha k))

theorem track_jac (ht : 0 < stretch t) (hx : Good x) (j : Fin 3) (Δ : ℝ) :
    HasDerivAt (fun s => jac Δ j t (track j t x s))
      ((stretch t * (n * Δ) - scalar Δ j t x) * jac Δ j t x) 0 := by
  have he : stretch t * (n * Δ) - scalar Δ j t x =
      ∑ k, 2 * Δ * t * (x k j - t) := by
    rw [← Finset.mul_sum]
    simp only [stretch, scalar, specialCoefficient, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [he, Finset.sum_mul]
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun k _ => path_weight ht (den_pos ht (hx.2.2 k) j) Δ)
  refine h.congr_deriv ?_
  simp only [path_zero, smul_eq_mul, jac]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, Finset.prod_erase_mul _ _ (Finset.mem_univ k)]

end Conjugate
end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
