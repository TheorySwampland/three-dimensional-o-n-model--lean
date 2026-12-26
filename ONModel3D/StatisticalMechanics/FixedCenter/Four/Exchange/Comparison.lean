module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Exchange.Total
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange.Result

/-! Apply the four-plane estimate on each sufficiently large periodic prism. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Exchange

open Filter
open Large (prismMap uniform side)
open Large.Charge (pairFamily)
open Five.Exchange (Cost network)
open Five.Closure (p scale)

variable {N : ℕ+} {i j : Fin N} {β : ℝ}

theorem Transfers.comparison {A : Cost N (6*β)} (h : Transfers β i j A)
    (hN : 8 ≤ N.val) (hβ : 0 < β) (hij : i ≠ j) : Closure.Comparison β i j hN := by
  obtain ⟨C, hC, T, hT, hh⟩ := h
  refine ⟨12*C+8, by positivity, min T (1/2), lt_min hT (by norm_num), ?_⟩
  intro t ht htt l hw
  have hs : ∀ᶠ k in atTop, 2 ≤ side k := Large.tendsto_side.eventually (eventually_ge_atTop 2)
  filter_upwards [hs, hh t ht (htt.trans_le (min_le_left _ _)) l hw] with k hk h₀
  filter_upwards [hs, h₀] with a ha h₁
  let T' := ZMod (side a) × ZMod (side k) × ZMod (side k)
  have hc : (Fintype.card T':ℝ) = side a * (side k:ℝ)^2 := by
    simp only [T', Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have he : (fun e : T' × Fin 3 => 2*(p*(2^l*(t*uniform e)))) =
      (fun e => scale l t * uniform e) := by
    funext e
    unfold scale
    ring
  let P := pairFamily 4 (N := N) hN
  have hg := reduce (s := fun e => t * uniform e) (l := l) (A := A) (C := C)
    (network hβ ha hk) P ht (htt.le.trans (min_le_right _ _)) hij
  rw [← Large.Plane.action_eq, he, hc] at hg
  exact hg h₁

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Exchange
end
