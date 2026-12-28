module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Radial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
import Mathlib.Tactic.FinCases

/-! The three charge patterns as real linear combinations of the
separated four-spin kernel. Reindexing the four slots is proved directly
from the magnetic moments by shrinking probability bumps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Critical Critical.Interaction QFTInfra.Foundation Filter MeasureTheory
open Collision.Split (bump bump_at)
open Mobius
open scoped ComplexConjugate Topology

/-- The first and third labels and their positions are exchanged together. -/
def Symmetric (P : Stress.Four) : Prop :=
  ∀ (l : Fin 4 → Fin 2) (q : Config 2 4), Function.Injective q →
    P (l ∘ swap) (q ∘ swap) = P l q

theorem permute_four {μ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2}
    (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K) (π : Equiv.Perm (Fin 4)) :
    ∀ (l : Fin 4 → Fin 2) (q : Config 2 4), Function.Injective q →
      K 4 (l ∘ π) (q ∘ π) = K 4 l q := by
  intro l q hi
  have h := FirstZero.Ball.word_limit hm hk l hi (F := fun j i => bump (q i) j)
    Rotation.radius_tendsto (fun j i => bump_at (q i) j)
  have hs := FirstZero.Ball.word_limit hm hk (l ∘ π) (hi.comp π.injective)
    (F := fun j i => bump (q (π i)) j) Rotation.radius_tendsto (fun j i => bump_at _ j)
  refine tendsto_nhds_unique hs (h.congr fun j => ?_)
  unfold FirstZero.Ball.RealWord mixedMoment
  apply integral_congr_ae
  filter_upwards with ω
  exact (Equiv.prod_comp π fun i => ω (componentTest (l i) (bump (q i) j))).symm

theorem symmetric_of_moments {μ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2}
    (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K) : Symmetric (K 4) :=
  permute_four hm hk swap

/-- The coefficient is the real part of the product of four polarization
coefficients. The factor `1/4` normalizes four copies of `(Φ₁ ± i Φ₂)/√2`. -/
def polarization (s : Fin 4 → ℝ) (l : Fin 4 → Fin 2) : ℝ :=
  (∏ i, if l i = 0 then (1 : ℂ) else (s i : ℂ) * Complex.I).re / 4

theorem polarization_neg (s : Fin 4 → ℝ) (l : Fin 4 → Fin 2) :
    polarization (-s) l = polarization s l := by
  have h (i : Fin 4) : (if l i = 0 then (1 : ℂ) else (((-s) i : ℝ) : ℂ) * Complex.I) =
      conj (if l i = 0 then (1 : ℂ) else (s i : ℂ) * Complex.I) := by
    split <;> simp
  simp only [polarization, h, ← map_prod, Complex.conj_re]

theorem polarization_permute (π : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ) (l : Fin 4 → Fin 2) :
    polarization (s ∘ π) (l ∘ π) = polarization s l := by
  simp only [polarization, Function.comp_apply]
  rw [Equiv.prod_comp π fun i => if l i = 0 then (1 : ℂ) else (s i : ℂ) * Complex.I]

theorem polarization_swap (s : Fin 4 → ℝ) (l : Fin 4 → Fin 2) :
    polarization (s ∘ swap) (l ∘ swap) = polarization s l :=
  polarization_permute swap s l

/-- Pair-normalized four-spin value for a charge pattern in radial order. -/
def pattern (P : Stress.Four) (Δ : ℝ) (s : Fin 4 → ℝ) (ξ : ℂ) : ℝ :=
  (4 * ‖ξ‖) ^ (2 * Δ) * ∑ l, polarization s l * P l (point ∘ frame ξ)

theorem pattern_neg (P : Stress.Four) (Δ : ℝ) (s : Fin 4 → ℝ) (ξ : ℂ) :
    pattern P Δ (-s) ξ = pattern P Δ s ξ := by
  simp only [pattern, polarization_neg]

/-- The relative power of the two products of distances is the only
factor introduced by returning to radial order. -/
theorem pattern_swap {P : Stress.Four} {Δ : ℝ} (hc : Stress.ConformalFour P Δ)
    (hs : Symmetric P) (s : Fin 4 → ℝ) {x : ℂ} (hx : Interior x) :
    pattern P Δ s (x ^ 2) =
      Spectrum.ratio (x ^ 2) ^ (2 * Δ) * pattern P Δ (s ∘ swap) (target x ^ 2) := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hx.square.ne_one))
  have hd := (Real.rpow_pos_of_pos (sq_pos_of_pos hp) (2 * Δ)).ne'
  simp only [pattern, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr swap.symm (Equiv.refl (Fin 2))) _ _ fun l => ?_
  change _ = _ * (_ * (polarization (s ∘ swap) (l ∘ swap) * P (l ∘ swap) _))
  have hpq := frame_transport hc (l ∘ swap) hx
  have he := hs l (point ∘ frame (x ^ 2)) (point_injective.comp hx.square.frame_injective)
  rw [Function.comp_assoc] at he
  rw [he] at hpq
  rw [polarization_swap, mul_left_comm _ (polarization s l) (P (l ∘ swap) _),
    hpq, Spectrum.ratio, Real.div_rpow (by positivity) (sq_nonneg _)]
  field_simp

/-- Alternating charges `+ - + -`. -/
def alternating : Fin 4 → ℝ := ![1, -1, 1, -1]

/-- Reversing the outside pair gives `+ - - +`. -/
def reversed : Fin 4 → ℝ := ![1, -1, -1, 1]

/-- Equal charges on each pair, `+ + - -`. -/
def pairedCharge : Fin 4 → ℝ := ![1, 1, -1, -1]

theorem alternating_swap : alternating ∘ swap = alternating := by
  funext i
  fin_cases i <;> rfl

theorem reversed_swap : reversed ∘ swap = -pairedCharge := by
  funext i
  fin_cases i <;> simp [reversed, pairedCharge, swap, Equiv.swap_apply_def]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
