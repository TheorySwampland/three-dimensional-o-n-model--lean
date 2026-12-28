module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Rounding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Modest

/-! Validity of the deterministic report conditions for every adjacent
pair at once, before choosing a height realization or a marked point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {α κ A a D q : ℝ}

theorem ready (W : Grid.Window) (k : ℕ) (hk : 4 ≤ (k : ℝ))
    (hs : Parameters α κ) (hA : 0 < A) (hsize : κ * A * 3 < 1)
    (ha : 0 ≤ a) (hD : 1 ≤ D) (hq : 0 ≤ q) :
    ∀ᶠ m : ℕ in atTop, ∀ N : Nets, N.k = k → ∀ n : ℕ,
      N.Scheduled (reportScale α κ) A n m →
      let L := reportSize α m
      let M := Mesh.depth A (reportScale α κ m)
      Chain.Variation.ModestAt W N.k (L : ℝ) ∧ PriceAt N.k W L ∧
      (∀ b, 65536 ≤ N.depth b) ∧
      (∀ b, N.depth b ≤ Real.exp (L : ℝ)) ∧
      (∀ b, patchCapacity N.k * N.depth b ^ 3 ≤ (L : ℝ)) ∧
      Real.exp (-(L : ℝ)) ≤ D * M ^ q * Real.exp (-(a * M)) := by
  have hL : Tendsto (fun m => (reportSize α m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Mesh.tendsto_size hs.alpha)
  filter_upwards [eventually_fits W k hs hA hsize ha hD hq,
    hL.eventually (Chain.Variation.modest W hk)] with m hm hmo N hk' n hn
  obtain ⟨hl, hu, hc, he, hp⟩ := hm
  rw [hk']
  refine ⟨hmo, hp, fun b => hl.trans (hn.depth_lower hA.le b),
    fun b => (hn.depth_upper hA.le b).trans hu, ?_, he⟩
  intro b
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (N.depth_one b)) (hn.depth_upper hA.le b) 3)
    (patchCapacity_pos k).le).trans hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
