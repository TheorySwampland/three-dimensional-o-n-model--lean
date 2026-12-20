module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Kernel
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Common
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Link
public import ONModel3D.StatisticalMechanics.LayerBridge.Marginal.Result

/-! The stationary contribution is negligible per site for a suitable
fixed separation. Both terms use the same normalized kernel, and the
same separation is used in the reverse entropy and two-row product
estimates, os/vector/surface.md, lines 12–40. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

open MeasureTheory LayerChain Prism Separation PhaseDiagram

variable {N : ℕ+} {k : Fin 3} {B : Finset Site} {β : ℝ} {r : ℕ} {t : ℤ}
    {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)}

theorem charge_le (D : Stack N) (hβ : 0 ≤ D.β) (r : ℕ) {E : ℝ}
    (h : PairUpper D.k D.B 0 (1+r) D.μ ν E) :
    charge D.k D.B hβ r 0 D.μ D.μ ≤ E + reverseEntropy D.B hβ D.μ r := by
  have he := contrast_middle D hβ r
  dsimp only at he
  rw [← he]
  unfold reading
  rw [contrast_rows D.stationary]
  exact kernel_log_le D hβ r h

theorem stationary_charge (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hm : spontaneousMagnetization N β = 0) (k : Fin 3)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, ∀ᶠ L : ℕ in atTop,
      charge k (face k L) hβ.le r 0 (isotropicState N β) (isotropicState N β) ≤
        ε * (face k L).card := by
  let i : Fin N := ⟨0,N.pos⟩
  let j : Fin N := ⟨1,hN⟩
  have hij : i ≠ j := fun he => Nat.zero_ne_one (congrArg Fin.val he)
  have hi := isotropicState_spec N β
  have hz := (isotropicState_spec N 0).2.1
  obtain ⟨r,h⟩ := simultaneous (Marginal.projectionRate hij hβ.le k) hij hN hβ hm (half_pos hε)
  refine ⟨r,?_⟩
  filter_upwards [h] with L hL
  obtain ⟨hr,ν,hu⟩ := hL
  have hc := charge_le (cubeStack k L hi.1 hi.2.1 hz) hβ.le r hu
  refine hc.trans ?_
  change ε / 2 * ((face k L).card : ℝ) + reverseEntropy (face k L) hβ.le
    (isotropicState N β) r ≤ ε * (face k L).card
  exact (add_le_add le_rfl hr).trans_eq (by rw [← add_mul,add_halves])

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
