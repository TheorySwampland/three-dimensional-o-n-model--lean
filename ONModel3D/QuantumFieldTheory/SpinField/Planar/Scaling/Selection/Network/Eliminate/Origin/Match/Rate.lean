module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Total.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Interval
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Choose the local block parameters and then a matching scale with small exploration cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match

open Filter NonGaussian
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root
open scoped Topology

/-- A fixed fine grid can meet any prescribed positive local threshold. -/
theorem parameters {ν : Grid.Law} (hν : IsFreeBoundaryState betaChi ν)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ (k : ℕ) (hk : 4 ≤ (k : ℝ)) (D m : ℝ),
      0 < D ∧ D ≤ m ∧ 20 ≤ m ∧ Block.LocalEstimate ν k (Grid.Window.standard k hk) D m ξ := by
  obtain ⟨δ, A, hδ, hA, hq⟩ := (Current.Twist.contact_bounds hν).charge
  obtain ⟨η, K, _, hη, _, hK, _, hg, _⟩ :=
    Record.Axis.both_of_charge_history hν hδ hA (Eventually.of_forall fun j => hq (2 ^ j))
  have hr := Pulse.residualFamily_regular hν Current.bounded_twist hη hK hg (Pulse.residualSplit hν)
  obtain ⟨m, D, hm, hD, hDm, hFine⟩ :=
    Block.localEstimate_of_regular hν hη hK hg (Equator.Window.Ramp.Shell.average_free hν) hr ξ hξ
  obtain ⟨k, hkFine, hk₀⟩ := (hFine.and (eventually_ge_atTop (4 : ℕ))).exists
  have hk : 4 ≤ (k : ℝ) := by exact_mod_cast hk₀
  exact ⟨k, hk, D, m, hD, hDm, by linarith only [hm], hkFine hk⟩

/-- Once the local scale multiplier is fixed, a single ratio makes the sparse
exploration cost small at all large radii. -/
theorem rate {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) {m : ℝ} (hm : 20 ≤ m) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ s : ℕ in atTop,
      let ℓ : ℝ := (s : ℝ) / M
      let L := ⌊m * ℓ⌋₊
      let n := Block.count L s
      ℓ ≤ (Block.width L : ℝ) ∧ 1000 * (Block.width L : ℝ) ≤ s ∧
        Block.averagePrice C 0 n < δ := by
  have hm₁ : 1 ≤ m := by linarith only [hm]
  have hm₀ : 0 < m := zero_lt_one.trans_le hm₁
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (Block.rate m)
    (Block.rate_pos hm₀)).const_mul (Block.price C 0)
  have he : ∀ᶠ M : ℝ in atTop,
      Block.price C 0 * M ^ (3 : ℝ) * Real.exp (-(Block.rate m * M)) < δ := by
    simpa only [mul_zero, mul_assoc, neg_mul] using ht.eventually_lt_const (by simpa using hδ)
  obtain ⟨M, hPrice, hM⟩ := (he.and
    (eventually_ge_atTop (max 1 (1000 * Block.span m)))).exists
  have hM₁ : 1 ≤ M := (le_max_left _ _).trans hM
  have hM₀ : 0 < M := zero_lt_one.trans_le hM₁
  refine ⟨M, hM₁, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop M] with s hs
  let ℓ : ℝ := (s : ℝ) / M
  have hℓ : 1 ≤ ℓ := (le_div_iff₀ hM₀).mpr (by rwa [one_mul])
  have hMℓ : M * ℓ = (s : ℝ) := mul_div_cancel₀ _ hM₀.ne'
  have hLow : M * ℓ / 131072 ≤ (s : ℝ) := by
    rw [hMℓ]
    exact div_le_self (Nat.cast_nonneg s) (by norm_num)
  have hHigh : (s : ℝ) ≤ 4 * M * ℓ := by
    rw [mul_assoc, hMℓ]
    linarith only [Nat.cast_nonneg (α := ℝ) s]
  have hSpan := Block.spans hm₁ hℓ ((le_max_right _ _).trans hM) hLow hHigh
  refine ⟨(le_mul_of_one_le_left (zero_le_one.trans hℓ) hm₁).trans
    (Block.rounded_width hm₁ hℓ).1, hSpan.ample, ?_⟩
  exact (Block.price_bound hC hM₁ (le_refl 0) hSpan.below hSpan.above).trans_lt hPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match
end
