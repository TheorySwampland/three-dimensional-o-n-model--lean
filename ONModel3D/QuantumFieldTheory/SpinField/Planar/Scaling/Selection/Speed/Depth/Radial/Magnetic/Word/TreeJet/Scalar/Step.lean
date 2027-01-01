module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Charge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The real step is used on each coefficient. Only the difference of the observed step is charged at the absolute input price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {I J : Type} [Fintype I] [Fintype J]
    {k n : ℕ} {r q δ ε η M C₀ K : ℝ} {v : Direction}

namespace Scalar

structure Step (D : Charge I) (E : Charge J) (q M η : ℝ) (T : (I → ℝ) → J → ℝ) : Prop where
  local_price : ∀ f : I → ℝ, ∀ K ≥ (0:ℝ), (∀ i, |f i| ≤ K) →
    E.absMean (T f) ≤ M*(D.inner f + D.outer f) + η*K
  inner_price : ∀ f : I → ℝ, ∀ K ≥ (0:ℝ), (∀ i, |f i| ≤ K) →
    E.inner (T f) ≤ M*D.outer f + η*K
  outer_price : ∀ f : I → ℝ, ∀ K ≥ (0:ℝ), (∀ i, |f i| ≤ K) →
    E.outer (T f) ≤ q*D.outer f + η*K

structure Travel (D : Charge I) (E : Charge J) (q M δ η : ℝ)
    (k : ℕ) (r : ℝ) (f : I → Direction) (g : J → Direction) : Prop where
  local_price : E.mass k r g ≤ M*(D.near k r f + D.far k r f) + δ*D.mass k r f + η
  inner_price : E.near k r g ≤ M*D.far k r f + δ*D.mass k r f + η
  outer_price : E.far k r g ≤ q*D.far k r f + δ*D.mass k r f + η

variable {D : Charge I} {E : Charge J} {T : (I → ℝ) → J → ℝ}
    {f : I → Direction} {g u : J → Direction}

theorem Step.lifted (h : Step D E q M η T) (hK : 0 ≤ K)
    (hf : ∀ i, testNorm k r (f i) ≤ K)
    (hu : ∀ n, slice r u n = T (slice r f n)) :
    Travel D E q M 0 (((k:ℝ)+1)*(η*K)) k r f u := by
  have ht : ∑ _i ∈ range (k+1), η*K = ((k:ℝ)+1)*(η*K) := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  constructor
  · rw [← E.sum_mean,zero_mul,add_zero,← ht,Charge.near,Charge.far,lift,lift,lift,
      ← sum_add_distrib,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun n hn => by rw [hu]; exact h.local_price _ _ hK (slice_bound hf hn)
  · rw [zero_mul,add_zero,← ht,Charge.near,Charge.far,lift,lift,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun n hn => by rw [hu]; exact h.inner_price _ _ hK (slice_bound hf hn)
  rw [zero_mul,add_zero,← ht,Charge.far,Charge.far,lift,lift,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun n hn => by rw [hu]; exact h.outer_price _ _ hK (slice_bound hf hn)

end Scalar

namespace Scalar
variable {D : Charge I} {E : Charge J} {T : (I → ℝ) → J → ℝ}
    {f : I → Direction} {g u : J → Direction} {ρ : ℝ}

theorem Travel.change (h : Travel D E q M 0 η k r f u)
    (hD : E.Domination M) (hm : 1 ≤ M) (_hd : 0 ≤ δ) (_hρ : 0 ≤ ρ)
    (h₁ : E.mass k r (g-u) ≤ δ*D.mass k r f + ρ) :
    Travel D E q M (M*δ) (η+M*ρ) k r f g := by
  have h₂ := mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hm)
  obtain ⟨hu,hp⟩ := hD.change k r g u
  constructor
  · linarith only [h₂,E.mass_sub k r g u,h.local_price,
      le_mul_of_one_le_left (E.mass_pos k r (g-u)) hm]
  · linarith only [hu,h.inner_price,h₂]
  linarith only [hp,h.outer_price,h₂]

theorem Travel.raise {σ τ : ℝ} (h : Travel D E q M δ η k r f g)
    (hd : δ ≤ σ) (he : η ≤ τ) : Travel D E q M σ τ k r f g := by
  have hi := mul_le_mul_of_nonneg_right hd (D.mass_pos k r f)
  exact ⟨h.local_price.trans (add_le_add (add_le_add le_rfl hi) he),
    h.inner_price.trans (add_le_add (add_le_add le_rfl hi) he),
    h.outer_price.trans (add_le_add (add_le_add le_rfl hi) he)⟩

theorem Step.travel (h : Step D E q M η T) (hK : 0 ≤ K)
    (hf : ∀ i, testNorm k r (f i) ≤ K)
    (hu : ∀ n, slice r u n = T (slice r f n))
    (hD : E.Domination M) (hm : 1 ≤ M) (_hd : 0 ≤ δ) (_hρ : 0 ≤ ρ)
    (h₁ : E.mass k r (g-u) ≤ δ*D.mass k r f + ρ) :
    Travel D E q M (M*δ) (((k:ℝ)+1)*(η*K)+M*ρ) k r f g :=
  (h.lifted hK hf hu).change hD hm _hd _hρ h₁

end Scalar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
