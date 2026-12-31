module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local.Price
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Cheap
import Mathlib.Tactic.Linarith

/-! Averaging the segment error under a law of bounded density.
Each slice through the segments is a translate of the original cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local

open PhaseDiagram Stiffness Stem

open MeasureTheory
open Color (amplitude)

variable {N : ℕ+} {β t T K η : ℝ} {Λ : Finset Site} {n d : ℕ}
    {ν P : ProbabilityMeasure (SpinConfiguration N)} {p : SpinSpace N}

theorem move_subset (hΛ : Λ ⊆ box n) {x : Site} (hx : x ∈ box (3*n)) :
    move x Λ ⊆ box (5*n) := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
  change x + z ∈ box (5*n)
  rw [Pressure.box_mem_iff] at hx ⊢
  intro j
  have h₁ := hx j
  have h₂ := (Pressure.box_mem_iff z n).mp (hΛ hz) j
  rw [Pi.add_apply]
  push_cast at *
  omega

theorem mean_price (hβ : 0 < β) (hν : IsGibbsState β ν) (hP : IsCheap ν K P)
    (hp : ‖p‖ = 1) (hT : 0 ≤ T) (t : ℝ) (hd : d ≤ n) (k : Fin 3)
    (hΛ : Λ ⊆ box n) (hi : ∀ x, Integrable (fun σ => max (toll (amplitude p σ) x - T) 0)
      P.toMeasure) (hE : ∀ S : Finset Site,
        ∑ x ∈ S, ∫ σ, max (toll (amplitude p σ) x - T) 0 ∂P.toMeasure ≤ 2 * (K + η * S.card)) :
    (∫ σ, bill β t n d k (amplitude p σ) ∂P.toMeasure) ≤
      (∑ x ∈ box (3*n), ∫ σ,
        clipped β (bondCost β * d + 2 * ((d + 1) * T)) Λ (amplitude p (StatisticalMechanics.shift x σ)) 0
          (Pi.single k (d:ℤ)) ∂P.toMeasure) +
        (box (3*n)).card * (2*T) + 4 * (d+1) * (K + η * (box (3*n)).card) := by
  set L := bondCost β * d + 2 * ((d + 1) * T)
  set Q := box (3*n)
  let E (x : Site) (σ : SpinConfiguration N) : ℝ :=
    2 * ∑ i ∈ Finset.range (d + 1), max (toll (amplitude p σ) (x + Pi.single k (i:ℤ)) - T) 0
  have hEi (x : Site) : Integrable (E x) P.toMeasure :=
    (integrable_finsetSum _ fun i _ => hi _).const_mul 2
  have hC (x : Site) : Integrable (fun σ => clipped β L Λ (amplitude p (StatisticalMechanics.shift x σ)) 0
      (Pi.single k (d:ℤ))) P.toMeasure :=
    (((continuous_clipped β L Λ 0 _).comp (Color.continuous_amplitude p)).comp
      (StatisticalMechanics.continuous_shift x)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hA (x : Site) : Integrable (fun σ => price β t n (amplitude p σ) x
      (x + Pi.single k (d:ℤ))) P.toMeasure :=
    ((continuous_price β t n _ _).comp (Color.continuous_amplitude p)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h₁ (x : Site) (hx : x ∈ Q) :
      (∫ σ, price β t n (amplitude p σ) x (x + Pi.single k (d:ℤ)) ∂P.toMeasure) ≤
      (∫ σ, clipped β L Λ (amplitude p (StatisticalMechanics.shift x σ)) 0 (Pi.single k (d:ℤ)) ∂P.toMeasure) +
        2*T + ∫ σ, E x σ ∂P.toMeasure := by
    have hconst : (∫ _ : SpinConfiguration N, 2*T ∂P.toMeasure) = 2*T := by simp
    have hCi : Integrable (fun σ =>
        clipped β L Λ (amplitude p (StatisticalMechanics.shift x σ)) 0 (Pi.single k (d:ℤ)) + 2*T)
        P.toMeasure := (hC x).add (integrable_const _)
    rw [← hconst, ← integral_add (hC x) (integrable_const _),
      ← integral_add hCi (hEi x)]
    refine integral_mono_ae (hA x) (hCi.add (hEi x)) ?_
    filter_upwards [hP.absolutelyContinuous (ae_inner hβ.le hν hp)] with σ hσ
    exact price_le hβ hσ hT t hd k hx (move_subset hΛ hx)
  unfold bill
  rw [integral_finsetSum _ fun x _ => hA x]
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine add_le_add_right ?_ _
  have h₂ : ∑ x ∈ Q, ∫ σ, E x σ ∂P.toMeasure = 2 * ∑ i ∈ Finset.range (d + 1), ∑ x ∈ Q,
      ∫ σ, max (toll (amplitude p σ) (x + Pi.single k (i:ℤ)) - T) 0 ∂P.toMeasure := by
    simp only [E, integral_const_mul, integral_finsetSum _ fun i _ => hi _, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  have h₃ (i : ℕ) (_ : i ∈ Finset.range (d + 1)) : ∑ x ∈ Q,
      ∫ σ, max (toll (amplitude p σ) (x + Pi.single k (i:ℤ)) - T) 0 ∂P.toMeasure ≤
        2 * (K + η * Q.card) := by
    have h := hE (Q.image (· + Pi.single k (i:ℤ)))
    rw [Finset.sum_image fun a _ b _ h => add_right_cancel h,
      Finset.card_image_of_injective _ (add_left_injective _)] at h
    exact h
  rw [h₂]
  have h₄ := Finset.sum_le_card_nsmul _ _ _ h₃
  rw [Finset.card_range, nsmul_eq_mul] at h₄
  push_cast at h₄
  linarith only [h₄]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local
end
