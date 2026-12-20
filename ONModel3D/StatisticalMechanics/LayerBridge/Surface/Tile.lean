module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Gap

/-! Propagate the boundary error of a cut of the transfer kernel to
the difference of two conditional log densities, os/vector/surface.md,
lines 42–52. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open LayerChain
variable {N : ℕ+} {β : ℝ}

private theorem gap_error (k : Fin 3) (hβ : 0 ≤ β) (r : ℕ) (t : ℤ)
    (σ τ : SpinConfiguration N) (A : (Finset Site → ℝ) →+ ℝ) (C : ℝ)
    (ha : ∀ n (u v : SpinConfiguration N),
      |A (fun B => logPower B hβ n u v)| ≤ (n+1:ℝ) * (6 * |β| * C)) :
    |A (fun B => gap k B hβ r t σ τ)| ≤ 4 * tileCost β r * C := by
  let P (n : ℕ) (u v : SpinConfiguration N) (B : Finset Site) := logPower B hβ n u v
  let M (u : SpinConfiguration N) (B : Finset Site) := middleLog k B hβ r t σ u
  have hm (u : SpinConfiguration N) : |A (M u)| ≤ 2 * tileCost β r * C := by
    let x := shift (Pi.single k t) u
    let y := shift (Pi.single k (t+1+r)) σ
    let z := shift (Pi.single k (t+(2*r:ℕ)+2)) u
    have he : M u = P r x y + P r z y - P (2*r+1) x z :=
      funext fun B => middleLog_eq k B hβ r t σ u
    rw [he, map_sub, map_add]
    refine (abs_sub _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add (ha r x y) (ha r z y))) (ha (2*r+1) x z)).trans_eq ?_)
    unfold tileCost
    push_cast
    ring
  change |A (M σ - M τ)| ≤ _
  rw [map_sub]
  exact (abs_sub _ _).trans ((add_le_add (hm σ) (hm τ)).trans_eq (by ring))

theorem gap_tile (k : Fin 3) (b m : ℕ) (hβ : 0 ≤ β) (r : ℕ) (t : ℤ)
    (σ τ : SpinConfiguration N) :
    |gap k (face k (radius b m)) hβ r t σ τ -
      (∑ x ∈ centers k b m, gap k (move x (face k b)) hβ r t σ τ)| ≤
      ((centers k b m).card : ℝ) * (4 * tileCost β r * rim k b) := by
  let A : (Finset Site → ℝ) →+ ℝ :=
    { toFun := fun F => F (face k (radius b m)) - ∑ x ∈ centers k b m, F (move x (face k b))
      map_zero' := by simp
      map_add' := by
        intro F G
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        ring }
  refine (gap_error k hβ r t σ τ A ((centers k b m).card * rim k b) ?_).trans_eq (by ring)
  intro n u v
  exact (logPower_tile k b m hβ n u v).trans_eq (by ring)

theorem gap_cut (k : Fin 3) (hβ : 0 ≤ β) {S B J : Finset Site} (h : S ⊆ B)
    (hJ : ∀ x ∈ neighborhood S, x ∈ B → x ∉ S → x ∈ J)
    (r : ℕ) (t : ℤ) (σ τ : SpinConfiguration N) :
    |gap k B hβ r t σ τ - (gap k S hβ r t σ τ + gap k (B \ S) hβ r t σ τ)| ≤
      4 * tileCost β r * J.card := by
  let A : (Finset Site → ℝ) →+ ℝ :=
    { toFun := fun F => F B - (F S + F (B \ S))
      map_zero' := by simp
      map_add' := by
        intro F G
        simp only [Pi.add_apply]
        ring }
  exact gap_error k hβ r t σ τ A J.card (logPower_cut hβ h hJ)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
