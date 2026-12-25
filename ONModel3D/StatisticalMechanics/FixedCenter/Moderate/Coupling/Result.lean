module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Tilt
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Tilted
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.Input
import Mathlib.Tactic.FieldSimp

/-! The comparison of the two laws which are tilted in two orthogonal planes. The spins
outside the two planes and the sums of the two squared radii have the same law under
both tilts. At fixed values of these, the shares are compared on the unit cube,
critical-state/work/moderate.md, section seven, item 2, and
center/exchange.md, on the tilts of two planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling

open MeasureTheory LeeYang PhaseDiagram Finset
open LayerBridge.Capacity (exchange)
open Large.Plane (localRatio)
open Exchange (tableRatio)
open scoped unitInterval

variable {N : ℕ+} {a b c d : Fin N} {V E : Type} [Fintype V] [Fintype E]
  {u v : E → V} {J : E → ℝ}

/-- The comparison of the shares at fixed spins. -/
theorem compare_share [DecidableEq V] {D δ L : ℝ} (h : Distinct a b c d) (hJ : ∀ e, 0 ≤ J e)
    (hD : ∀ i, ∑ e, (if u e = i ∨ v e = i then J e else 0) ≤ D) (hδ : 0 < δ) (hL : 0 ≤ L)
    (t : E → ℝ) {Φ Ψ : (V → ℝ) → ℝ} (hΦ : ContinuousOn Φ (Set.Icc 0 1))
    (hΨ : ContinuousOn Ψ (Set.Icc 0 1))
    (hc : ∀ x y : V → ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → Ψ y ≤ Φ x +
      L * (univ.filter fun i => factor D δ * x i < y i).card) (η : V → Spin N) :
    shareMean a b c d u v J (fun η s => tilted a b c d u v J t η s * Ψ (first a b c d η s)) η ≤
      shareMean a b c d u v J (fun η s => tilted a b c d u v J t η (complement s) *
        Φ (first a b c d η s)) η + L * δ * (shareMean a b c d u v J (fun η s =>
          tilted a b c d u v J t η s * Real.log (tilted a b c d u v J t η s)) η -
        shareMean a b c d u v J (tilted a b c d u v J t) η *
          Real.log (shareMean a b c d u v J (tilted a b c d u v J t) η /
            shareMean a b c d u v J (fun _ _ => 1) η)) := by
  have hq : Continuous fun s : V → I => ((η,s) : (V → Spin N) × (V → I)) :=
    continuous_const.prodMk continuous_id
  have cf : Continuous fun s => first a b c d η s := continuous_first.comp hq
  have cw0 := (continuous_shareWeight (u := u) (v := v) (J := J) h).comp hq
  have ct0 := (continuous_ratio (u := u) (v := v) (J := J) t h).comp hq
  have cw : Continuous fun s => shareWeight u v J a b c d η s := cw0
  have ct : Continuous fun s => tilted a b c d u v J t η s := ct0
  have hm := compare_symmetric hδ hL (w := shareWeight u v J a b c d η)
    (B := tilted a b c d u v J t η) (Φ := fun s => Φ (first a b c d η s))
    (Ψ := fun s => Ψ (first a b c d η s)) cw ct (hΦ.comp_continuous cf fun s => first_mem h η s)
    (hΨ.comp_continuous cf fun s => first_mem h η s) (shareWeight_pos η) (tilted_pos hJ t η)
    (fun s r hsr => Exchange.tableRatio_mono hJ t (first_mono η hsr)) (shareWeight_complement η)
    (shareWeight_lattice η hJ) (shareWeight_flat h hJ hD η) fun x y hxy => by
      refine (hc _ _ (first_mem h η x).1 (first_mono η hxy) (first_mem h η y).2).trans ?_
      refine add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (card_le_card fun i hi => ?_)) hL) _
      rw [mem_filter] at hi ⊢
      refine ⟨hi.1, lt_of_not_ge fun hn => hi.2.not_ge ?_⟩
      change both a b c d (η i) * (y i).val ≤ factor D δ * (both a b c d (η i) * (x i).val)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hn (both_nonneg _)
  simpa only [shareMean, mul_one] using hm

/-- The comparison of the laws which are tilted in the two planes. -/
theorem transfer {D δ : ℝ} (hδ : 0 < δ) : Exchange.Transfer N D δ := by
  refine ⟨factor D δ, one_le_factor D hδ, ?_⟩
  intro V E _ _ _ u v J _ hJ hD a b c d hab hcd hac had hbc hbd t L hL Φ Ψ hΦ hΨ hc
  have h : Distinct a b c d := ⟨hab,hcd,hac,had,hbc,hbd⟩
  have hZ := partition_exchange_pos (N := N) u v J
  have cB := continuous_tilted u v J h t
  have j1 := integrable_reading (u := u) (v := v) (J := J) h
    (r := fun η s => tilted a b c d u v J t η s * Ψ (first a b c d η s)) (cB.mul (continuous_read h hΨ))
  have j2 := integrable_reading (u := u) (v := v) (J := J) h
    (r := fun η s => tilted a b c d u v J t η (complement s) * Φ (first a b c d η s))
    ((continuous_tilted_complement u v J h t).mul (continuous_read h hΦ))
  have j3 := integrable_reading (u := u) (v := v) (J := J) h
    (r := fun η s => tilted a b c d u v J t η s * Real.log (tilted a b c d u v J t η s))
    (cB.mul (cB.log fun p => (tilted_pos hJ t p.1 p.2).ne'))
  have hF := integral_entropy (mul_nonneg hL hδ.le) (mean_ratio_pos (a := a) (b := b) hJ t) j1 j2 j3
    (integrable_reading (u := u) (v := v) (J := J) h cB)
    (integrable_reading (u := u) (v := v) (J := J) h (r := fun _ _ => 1) continuous_const)
    (shareMean_pos h cB (tilted_pos hJ t))
    (shareMean_pos h (r := fun _ _ => 1) continuous_const fun _ _ => one_pos)
    (integral_one u v J h).symm
    ((integral_ratio u v J h t).symm.trans (div_mul_cancel₀ _ hZ.ne').symm)
    (compare_share h hJ hD hδ hL t hΦ hΨ hc)
  rw [← integral_first u v J h t hΨ, ← integral_second u v J h t hΦ, ← integral_log h hJ t] at hF
  have he (A B K m l : ℝ) {Z : ℝ} (hZ : 0 < Z) :
      (A + K * (B - m * Z * l)) / Z = A / Z + K * (B / Z - m * l) := by
    field_simp
  exact (div_le_div_of_nonneg_right hF hZ.le).trans_eq (he _ _ _ _ _ hZ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling
end
