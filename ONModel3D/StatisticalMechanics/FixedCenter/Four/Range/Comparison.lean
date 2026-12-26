module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Range.Selection
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Result

/-! The last step in the large magnetization comparison. The unused
coordinate is chosen before selecting the sampling scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range

open Filter PhaseDiagram Moderate Upper
open scoped Topology

variable {N : ℕ+} {β : ℝ} {a b c d : Fin N}

def Prices (N : ℕ+) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {a b c d : Fin N} (hab : a ≠ b),
    a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ {k : ℕ} {β s h t : ℝ}, 0 < β → 0 ≤ s → s ≤ 1 → 0 < h → h ≤ 1 → 0 < t →
      Cost.Input hab (dyadicAction β a b k s h) c d h t C

def Comparison (β : ℝ) (hab : a ≠ b) (c : Fin N) : Prop :=
  ∀ (d : Fin N) (C : ℝ), 0 < C →
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ {k : ℕ} {s h : ℝ}, Pressure.Window β a b k u s h →
      ∀ {p t : ℝ}, 0 < p → p ≤ 1 / 2 → h = p * t → t ≤ 1 →
      Cost.Input hab (dyadicAction β a b k s h) c d h t C →
      let M := level β a b k s h
      let n : ℝ := Fintype.card (DyadicTorus k)
      let H := dyadicAction β a b k s h
      let L := slack u
      h * M * spread β a b c k s h * n ≤ L * (Variance.chance p H
        (fun ω σ => expense h t M (Cost.data hab H t L ω σ)) + u ^ 10 * n)

theorem upper_of_comparison (hN : 8 ≤ N.val) (hβ : 0 < β) (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) (hp : Prices N) (hc : Comparison β hab c) :
    Pressure.Upper β a b c := by
  obtain ⟨d, hdc, hda, hdb⟩ := Large.Window.exists_axis (by omega : 4 ≤ N.val) a b c
  obtain ⟨C, hC, hI⟩ := hp
  filter_upwards [selection hab hβ, hc d C hC] with u hsel hb
  filter_upwards [hsel] with k hk s h w hm
  obtain ⟨p, t, hp, hp₁, he, ht, ht₁, hest⟩ := hk s h w hm
  have hi := hI (k := k) hab hca.symm hda.symm hcb.symm hdb.symm hdc.symm
    hβ w.plane w.sle w.hpos w.upper ht
  have hn : 0 < (Fintype.card (DyadicTorus k) : ℝ) := by positivity
  exact le_of_mul_le_mul_right ((hb w hp hp₁ he ht₁ hi).trans hest) hn

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range
end
