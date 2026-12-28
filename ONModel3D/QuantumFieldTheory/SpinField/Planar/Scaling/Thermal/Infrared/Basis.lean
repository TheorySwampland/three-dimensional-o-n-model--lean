module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Exterior
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A fixed finite collection of exterior magnetic tests separates a
finite radial band. Apply these tests at scale `2⁻ʲ` to the prediction
on the wall sixteen times smaller, as in Ir8 (8). -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {L : ℕ → Row} {G : ℝ → ℝ} {H : Dipole} {r S z : ℕ → ℝ} {e α C : ℝ}
  {B : Band V e α} {w : ℕ → V}

/-- Read a common finite list of coordinates on the band at every
dyadic radius. No growth condition on the vectors is imposed. -/
def Coordinates (L : ℕ → Row) (G : ℝ → ℝ) (H : Dipole) (r S z : ℕ → ℝ)
    (B : Band V e α) (w : ℕ → V) : Prop :=
  (∀ j : ℕ, B.dilate (w (j+1)) = w j) ∧
    ∃ (N : ℕ) (F : V →ₗ[ℝ] (Fin N → ℝ)), Function.Injective F ∧
      ∀ (j : ℕ) (n : Fin N), ∃ Y : ℕ → Observable, (∀ i σ, |Y i σ| ≤ 1) ∧
        Tendsto (fun i => pairing (L i).state (layer L G H r S z (j+4) 1 i) (Y i))
          atTop (𝓝 (F (w j) n))

private theorem BoundedTests.limit (h : BoundedTests L G H C) (hC : 0 < C)
    (hS : Tendsto S atTop atTop) (hr : ∀ i, 1 ≤ r i)
    (hs : Tendsto (fun i => r i / S i) atTop (𝓝 0)) (hz : ∀ i, 0 < z i)
    {j : ℕ} {b c : ℝ} (hb : ∀ a : ℝ, b < a → ∀ᶠ i in atTop, back L G H r S z j i < a)
    {Y : ℕ → Observable} (hY : ∀ i σ, |Y i σ| ≤ 1)
    (ht : Tendsto (fun i => pairing (L i).state (layer L G H r S z j 1 i) (Y i))
      atTop (𝓝 c)) : |c| ≤ C*b := by
  by_contra! hn
  obtain ⟨a, ha, ha'⟩ := exists_between ((lt_div_iff₀' hC).mpr hn)
  apply ((lt_div_iff₀' hC).mp ha').not_ge
  apply le_of_tendsto ht.abs
  filter_upwards [hS.eventually_gt_atTop 0, h, hb _ ha,
    hs.eventually_lt_const (show 0 < ((2:ℝ)^j)⁻¹ by positivity)] with i hi hu hw hi'
  have hle := ((div_lt_iff₀ hi).mp hi').le
  rw [layer, one_mul]
  exact (hu _ _ _ (hr i) hle (hz i).le _ (hY i)).trans
    (mul_le_mul_of_nonneg_left hw.le hC.le)

/-- Uniformly bounded readings of a separating family control the
radial norm. The numerical constant depends on the family and the
endpoint, and will disappear in the spectral contraction. -/
theorem Coordinates.reachable (h : Coordinates L G H r S z B w)
    (hc : BoundedTests L G H C) (hC : 0 < C)
    (hS : Tendsto S atTop atTop) (hr : ∀ i, 1 ≤ r i)
    (hs : Tendsto (fun i => r i / S i) atTop (𝓝 0)) (hz : ∀ i, 0 < z i)
    (hb : ∀ (j : ℕ) (b : ℝ), ((2:ℝ)^j)^(e+α) < b →
      ∀ᶠ i in atTop, back L G H r S z j i < b) :
    B.Reachable (w 0) := by
  obtain ⟨hv, N, F, hi, hf⟩ := h
  have : FiniteDimensional ℝ V := FiniteDimensional.of_injective F hi
  obtain ⟨K, _, hk⟩ := F.injective_iff_antilipschitz.mp hi
  refine ⟨(K : ℝ) * C * ((2:ℝ)^4)^(e+α), fun j => ⟨w j, ?_, ?_⟩⟩
  · induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ]
      change (B.dilate ^ j) (B.dilate (w (j+1))) = w 0
      rw [hv, ih]
  · have hu : ‖F (w j)‖ ≤ C * ((2:ℝ)^(j+4))^(e+α) := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro n
      obtain ⟨Y, hy, ht⟩ := hf j n
      rw [Real.norm_eq_abs]
      exact hc.limit hC hS hr hs hz (hb (j+4)) hy ht
    have ht := hk.le_mul_dist (w j) 0
    rw [dist_zero_right, map_zero, dist_zero_right] at ht
    refine ht.trans ((mul_le_mul_of_nonneg_left hu K.property).trans_eq ?_)
    rw [pow_add, Real.mul_rpow (by positivity) (by positivity)]
    ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
