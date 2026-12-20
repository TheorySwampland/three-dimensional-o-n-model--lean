module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Local
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Separation
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Rate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The separating-surface estimate at the two collars of a projected
window on a finite quotient, os/vector/bridge.md, lines 40–48 and
os/vector/patch.md, lines 58–67. The bound is uniform in the pinning
weights and the torus size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open Filter
open scoped Topology

open MeasureTheory LeeYang PhaseDiagram LayerChain Strip

variable {K T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {a j : Fin N} {β : ℝ} {p : Site →+ T} {k : Fin 3} {L w : ℕ} {t : K → ℤ}
    {U V : (T → Spin N) → ℝ}

omit [DecidableEq T] in
theorem exchange_eq_torus (β : ℝ) (p : Site →+ T) (σ : T → Spin N) :
    exchange Prod.fst (torusTarget p) (fun _ => β) σ = β * torusEnergy p σ := by
  simp only [exchange,Fintype.sum_prod_type,torusEnergy,torusTarget,Finset.mul_sum]

omit [DecidableEq T] in
theorem cost_le {r : T → ℝ} (hβ : 0 ≤ β)
    (h : (∑ e : T × Fin 3, (r e.1 - r (torusTarget p e))^2) ≤
      288 * ((face k L).card : ℝ) / w) :
    cost Prod.fst (torusTarget p) (fun _ => β) r ≤
      288 * β / (w:ℝ) * (face k L).card := by
  rw [cost,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left h hβ).trans_eq (by ring)

theorem torus_ratio (h : Chart p k L w t) (b : K) (hβ : 0 ≤ β) (haj : a ≠ j)
    (hU : Allowed a U) (hV : Allowed a V) (hu : Fixed a j U) (hv : Fixed a j V)
    (hs : Separates Prod.fst (torusTarget p) (region p k L (t b) (2*w))
      (collar p k L (t b) (2*w)) U V)
    (ht : Separates Prod.fst (torusTarget p) (region p k L (t b) (4*w))
      (collar p k L (t b) (4*w)) U V) :
    |ratio (fun W => Real.log (partition (fun σ => β * torusEnergy p σ + W σ))) U V| ≤
      price j β w * (face k L).card := by
  have hw : (1:ℝ) ≤ w := Nat.one_le_cast.mpr h.pos
  have hc (u : ℕ) (hu : u ≤ L) :
      ((collar p k L (t b) u).card : ℝ) ≤ 64 * (face k L).card := by
    exact_mod_cast collar_card p k (t b) hu
  have hb : Bounded Prod.fst (torusTarget p) (fun _ => β) (6*β) :=
    bounded_perm (fun i => p (Pi.single i 1)) β
  have hl : 0 < 1 / (w:ℝ) := one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hw)
  have hm : 1 / (w:ℝ) ≤ (w:ℝ)^2 :=
    (one_div_le_one_div_of_le zero_lt_one hw).trans (by simpa using one_le_pow₀ hw (n := 2))
  obtain ⟨r,hr,hr',he⟩ := collar_ramp h b
  have hL := h.wide
  have hbound := separated_bound hs ht hb (fun _ => hβ) (mul_nonneg (by norm_num) hβ)
    haj hU hV hu hv hr hr' (hc _ (by omega)) (hc _ (by omega)) hl hm
  simp_rw [exchange_eq_torus] at hbound
  refine hbound.trans ?_
  have hg := mul_le_mul_of_nonneg_right (cost_le hβ he)
    (sq_nonneg (Real.log ((w:ℝ)^2) - Real.log (1/(w:ℝ))))
  unfold price
  linarith only [hg]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
