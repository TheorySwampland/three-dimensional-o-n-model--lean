module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Sublinear
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Cheap
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Limit
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Under a law whose cost is small against the volume of a box, the mean free
distance of a long step, averaged over the box, is a small multiple of the
length. Otherwise the averages of such laws would have a translation-invariant
Gibbs limit in which the free distance grows linearly, continuity/stem.md
section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory PhaseDiagram
open Color (amplitude)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν P : ProbabilityMeasure (SpinConfiguration N)} {p : SpinSpace N}

/-- The part of a long step above a level is paid by high costs of the amplitudes. -/
theorem step_excess_le {a : Site → ℝ} (hβ : 0 < β) (ha : IsInner a) (x : Site) (k : Fin 3) (n : ℕ)
    (T : ℝ) : max (distance β a x (x + Pi.single k (n : ℤ)) - (bondCost β * n + 2 * ((n + 1) * T))) 0 ≤
      2 * ∑ i ∈ Finset.range (n + 1), max (toll a (x + Pi.single k (i : ℤ)) - T) 0 := by
  have h0 : 0 ≤ ∑ i ∈ Finset.range (n + 1), max (toll a (x + Pi.single k (i : ℤ)) - T) 0 :=
    Finset.sum_nonneg fun i _ => le_max_right _ _
  refine max_le ?_ (by positivity)
  have h1 := distance_line hβ ha x k n
  have h2 : segment a x k n - (n + 1) * T ≤
      ∑ i ∈ Finset.range (n + 1), max (toll a (x + Pi.single k (i : ℤ)) - T) 0 := by
    have h3 : segment a x k n - (n + 1) * T =
        ∑ i ∈ Finset.range (n + 1), (toll a (x + Pi.single k (i : ℤ)) - T) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, segment]
      push_cast
      rfl
    rw [h3]
    exact Finset.sum_le_sum fun i _ => le_max_left _ _
  linarith only [h1, h2]

/-- The free distances of steps are integrable under a cheap law. -/
theorem integrable_step (hN : 2 ≤ N.val) (hβ : 0 < β) {K : ℝ} (hν : IsGibbsState β ν)
    (hP : IsCheap ν K P) (hp : ‖p‖ = 1) (x : Site) (k : Fin 3) (n : ℕ) :
    Integrable (fun σ => distance β (amplitude p σ) x (x + Pi.single k (n : ℤ))) P.toMeasure := by
  obtain ⟨T, -, h⟩ := exists_cheap_toll (N := N) hN hβ.le
  have hi := (h ν P K hν hP p hp ∅).1
  have h1 : Integrable (fun σ => bondCost β * n + 2 * segment (amplitude p σ) x k n) P.toMeasure :=
    (integrable_const _).add ((integrable_finsetSum _ fun i _ => hi _).const_mul 2)
  refine h1.mono' (measurable_distance β p _ _).aestronglyMeasurable ?_
  filter_upwards [hP.absolutelyContinuous (ae_inner hβ.le hν hp)] with σ hσ
  rw [Real.norm_of_nonneg (distance_nonneg hβ.le hσ.nonneg _ _)]
  exact distance_line hβ hσ x k n

/-- The averages of long steps against clipped distances in the averaged law. -/
theorem sum_step_le (hβ : 0 < β) {K δ T : ℝ} (hν : IsGibbsState β ν)
    (hP : IsCheap ν K P) (hp : ‖p‖ = 1) (hN : 2 ≤ N.val)
    (hi : ∀ x, Integrable (fun σ => max (toll (amplitude p σ) x - T) 0) P.toMeasure)
    (hT : ∀ S : Finset Site, ∑ x ∈ S, ∫ σ, max (toll (amplitude p σ) x - T) 0 ∂P.toMeasure ≤
      2 * (K + δ * S.card)) (Λ : Finset Site) (k : Fin 3) (n : ℕ) (Q : Finset Site) :
    ∑ x ∈ Q, ∫ σ, distance β (amplitude p σ) x (x + Pi.single k (n : ℤ)) ∂P.toMeasure ≤
      ∑ x ∈ Q, ∫ σ, clipped β (bondCost β * n + 2 * ((n + 1) * T)) Λ (amplitude p (shift x σ)) 0
        (Pi.single k (n : ℤ)) ∂P.toMeasure + 4 * (n + 1) * (K + δ * Q.card) := by
  set L := bondCost β * n + 2 * ((n + 1) * T)
  let E (x : Site) (σ : SpinConfiguration N) : ℝ :=
    2 * ∑ i ∈ Finset.range (n + 1), max (toll (amplitude p σ) (x + Pi.single k (i : ℤ)) - T) 0
  have hE (x : Site) : Integrable (E x) P.toMeasure :=
    (integrable_finsetSum _ fun i _ => hi _).const_mul 2
  have hC (x : Site) : Integrable (fun σ => clipped β L Λ (amplitude p (shift x σ)) 0
      (Pi.single k (n : ℤ))) P.toMeasure :=
    (((continuous_clipped β L Λ 0 _).comp (Color.continuous_amplitude p)).comp
      (continuous_shift x)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 (x : Site) : ∫ σ, distance β (amplitude p σ) x (x + Pi.single k (n : ℤ)) ∂P.toMeasure ≤
      ∫ σ, clipped β L Λ (amplitude p (shift x σ)) 0 (Pi.single k (n : ℤ)) ∂P.toMeasure +
        ∫ σ, E x σ ∂P.toMeasure := by
    rw [← integral_add (hC x) (hE x)]
    refine integral_mono_ae (integrable_step hN hβ hν hP hp x k n) ((hC x).add (hE x)) ?_
    filter_upwards [hP.absolutelyContinuous (ae_inner hβ.le hν hp)] with σ hσ
    have h2 := distance_le_clipped (a := amplitude p (shift x σ)) hβ (fun y => hσ (x + y)) L Λ 0
      (Pi.single k (n : ℤ))
    rw [distance_shift, add_zero] at h2
    exact h2.trans (add_le_add_right (step_excess_le hβ hσ x k n T) _)
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add_right ?_ _
  have h3 : ∑ x ∈ Q, ∫ σ, E x σ ∂P.toMeasure = 2 * ∑ i ∈ Finset.range (n + 1), ∑ x ∈ Q,
      ∫ σ, max (toll (amplitude p σ) (x + Pi.single k (i : ℤ)) - T) 0 ∂P.toMeasure := by
    simp only [E, integral_const_mul, integral_finsetSum _ fun i _ => hi _, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  have h4 (i : ℕ) (_ : i ∈ Finset.range (n + 1)) : ∑ x ∈ Q,
      ∫ σ, max (toll (amplitude p σ) (x + Pi.single k (i : ℤ)) - T) 0 ∂P.toMeasure ≤
        2 * (K + δ * Q.card) := by
    have h5 := hT (Q.image (· + Pi.single k (i : ℤ)))
    rw [Finset.sum_image fun a _ b _ h => add_right_cancel h,
      Finset.card_image_of_injective _ (add_left_injective _)] at h5
    exact h5
  rw [h3]
  have h6 := Finset.sum_le_card_nsmul _ _ _ h4
  rw [Finset.card_range, nsmul_eq_mul] at h6
  push_cast at h6
  linarith only [h6]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
