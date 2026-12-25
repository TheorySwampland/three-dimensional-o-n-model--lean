module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Volume
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Lattice
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Small
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Growth

/-! The increase of the lattice pressure read from the excess at a small field, moderate.md,
section 6, items 4 and 5. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure

open Set LeeYang PhaseDiagram
open LayerBridge.Capacity (mean_const mean_mono)

variable {N : ℕ+} {β : ℝ} {a b c : Fin N} {k : ℕ}

/-- The logarithm of the lattice expectation in the easy plane. -/
noncomputable def growth (β : ℝ) (a b : Fin N) (k : ℕ) (s : ℝ) : ℝ :=
  Real.log (mean (Large.action β (dyadicProjection k)) (fun σ : DyadicTorus k → Spin N =>
    Real.exp (s * ∑ x, (planar a b (σ x) - 2 / N))))

theorem growth_le (hβ : 0 ≤ β) (hab : a ≠ b) (hc : c ∈ outer a b) {r h M : ℝ} (hr : 0 ≤ r)
    (hh : 0 ≤ h) (hM : 0 ≤ M) (hD : ∀ s ∈ Icc 0 r, excess β a b c k s h ≤ M) :
    growth β a b k (r * planeRatio N) ≤ volume k * (h * level β a b k 0 h + r * M) := by
  have hV := volume_pos k
  have hN := size_pos N
  have hN2 : (0 : ℝ) ≤ (N : ℕ) - 2 := card_outer hab ▸ Nat.cast_nonneg _
  have h1 : growth β a b k (r * planeRatio N) ≤
      Real.log (partition (dyadicAction β a b k r 0)) -
        Real.log (partition (dyadicAction β a b k 0 0)) - volume k * (r * (2 / (N : ℕ))) :=
    log_plane_le β (dyadicProjection k) a b r
  have h2 := level_le_pressure (β := β) (a := a) (b := b) k r 0 h
  have h3 := level_le_pressure (β := β) (a := a) (b := b) k 0 h 0
  have h4 : 0 ≤ volume k * ((h - 0) * level β a b k r 0) := by
    have := level_nonneg hβ hab k hr le_rfl
    rw [sub_zero]
    positivity
  have h5 := sub_le_of_deriv (g := fun s => (2 / (N : ℕ) + M) * s) (g' := fun _ => 2 / (N : ℕ) + M)
    hr (fun s _ =>
      (pressure_deriv_plane (β := β) (k := k) hab hc s h).continuousAt.continuousWithinAt)
    (continuous_const.mul continuous_id).continuousOn
    (fun s _ => pressure_deriv_plane hab hc s h)
    (fun s _ => by simpa using (hasDerivAt_id s).const_mul (2 / (N : ℕ) + M)) fun s hs => by
      have h6 := hD s ⟨hs.1.le, hs.2.le⟩
      have h7 : ((N : ℕ) - 2) / (N : ℕ) * excess β a b c k s h ≤ 1 * M := by
        refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans
          (mul_le_mul_of_nonneg_right ?_ hM)
        rw [div_le_one hN]
        linarith
      linarith
  rw [← sub_div, div_le_iff₀ hV] at h5
  linarith

theorem excess_le_one (hab : a ≠ b) (hc : c ∈ outer a b) (s h : ℝ) :
    excess β a b c k s h ≤ 1 := by
  have hH := continuous_dyadic β a b k s h
  have h1 : 0 ≤ mean (dyadicAction β a b k s h) (square c) :=
    (mean_const hH 0).symm.trans_le (mean_mono hH continuous_const (continuous_square c)
      fun σ => Finset.sum_nonneg fun x _ => sq_nonneg _)
  have := volume_pos k
  have h2 : 0 ≤ (N : ℕ) / volume k * mean (dyadicAction β a b k s h) (square c) := by positivity
  rw [excess_eq hab hc]
  linarith

/-- The bound for a large anisotropy. -/
theorem growth_trivial (hβ : 0 ≤ β) (hab : a ≠ b) (hc : c ∈ outer a b) {r : ℝ} (hr : 0 ≤ r) :
    growth β a b k (r * planeRatio N) ≤ volume k * r := by
  refine (growth_le hβ hab hc hr le_rfl zero_le_one fun s _ => excess_le_one hab hc s 0).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure
end
