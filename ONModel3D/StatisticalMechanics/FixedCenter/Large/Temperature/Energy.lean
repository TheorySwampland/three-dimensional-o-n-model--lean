module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature.Circle
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Dyadic
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Identity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The change of the bond energy in a homogeneous field,
uniform-phase-diagram/ordering/circle.md, (2) and lines 24–30. The bound on the
variance of the energy and the bound on the susceptibility control the mixed
derivative, and integration from zero field gives the energy increase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature

open MeasureTheory Filter LeeYang PhaseDiagram Response
open LayerBridge.Capacity (variance_nonneg)
open QuantumFieldTheory.SpinField.Critical.Activation (total continuous_total)
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {β : ℝ} (p : Site →+ T)
  {e a : Fin N} {h : ℝ}

theorem level_nonneg (hβ : 0 ≤ β) (ha : a ≠ e) (hh : 0 < h) : 0 ≤ level β p e h := by
  have h1 := Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => pair_nonneg β p hβ ha hh x
  rw [sum_pair β p ha hh] at h1
  have h2 := mul_nonneg h1 hh.le
  rwa [div_mul_cancel₀ _ hh.ne'] at h2

theorem mean_energy : mean (tilt β p e h) (torusEnergy p) =
    Fintype.card T * ∑ i : Fin 3, two β p e h (p (Pi.single i 1)) := by
  have hc (t : T) (i : Fin 3) := continuous_inner (N := N) t (t + p (Pi.single i 1))
  have h1 := mean_finset_sum β p e h Finset.univ (F := fun t σ => ∑ i : Fin 3,
    ⟪(σ t).val, (σ (t + p (Pi.single i 1))).val⟫_ℝ) fun t => continuous_finsetSum _ fun i _ => hc t i
  refine h1.trans ?_
  have h2 (t : T) : mean (tilt β p e h) (fun σ => ∑ i : Fin 3,
      ⟪(σ t).val, (σ (t + p (Pi.single i 1))).val⟫_ℝ) =
        ∑ i : Fin 3, two β p e h (p (Pi.single i 1)) := by
    rw [mean_finset_sum β p e h _ (hc t)]
    simp only [mean_inner, add_sub_cancel_left]
  simp [h2]

theorem energy_deriv (h : ℝ) : HasDerivAt (fun s => mean (tilt β p e s) (torusEnergy p))
    (covariance (tilt β p e h) (torusEnergy p) (total e)) h :=
  mean_deriv (continuous_action β p) (continuous_torusEnergy N p) (continuous_total e T) h

/-- The mixed derivative of the pressure. -/
theorem abs_mixed_le (hβ : 0 ≤ β) (ha : a ≠ e) (hh : 0 < h) {C m : ℝ} (hC : 0 ≤ C)
    (hm : level β p e h ≤ m) (hv : covariance (tilt β p e h) (torusEnergy p) (torusEnergy p) ≤
      C * h^(-(2/3):ℝ) * Fintype.card T) :
    |covariance (tilt β p e h) (torusEnergy p) (total e)| ≤
      Fintype.card T * (Real.sqrt (C * m) * h^(-(5/6):ℝ)) := by
  let V : ℝ := Fintype.card T
  have hV : 0 ≤ V := Nat.cast_nonneg _
  have hm0 : 0 ≤ m := (level_nonneg p hβ ha hh).trans hm
  have h1 : covariance (tilt β p e h) (total e) (total e) ≤ V * (m / h) :=
    (variance_total_le β p hβ ha hh).trans (by gcongr)
  have h2 := covariance_sq_le (continuous_tilt β p e h) (continuous_torusEnergy N p)
    (continuous_total e T)
  refine abs_le_of_sq_le_sq (h2.trans ((mul_le_mul hv h1
    (variance_nonneg (continuous_tilt _ _ _ _) (continuous_total _ _))
      (by positivity)).trans_eq ?_)) (by positivity)
  have h3 : (h^(-(5/6):ℝ))^2 = h^(-(2/3):ℝ) / h := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_sub_one hh.ne']
    norm_num
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), h3]
  change _ * V * (V * _) = V^2 * _
  ring

/-- The increase of the energy between no field and a positive field. -/
theorem energy_increase (hβ : 0 ≤ β) (ha : a ≠ e) (hh : 0 < h) (h1 : h ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ s : ℝ, 0 < s → s ≤ 1 →
      covariance (tilt β p e s) (torusEnergy p) (torusEnergy p) ≤
        C * s^(-(2/3):ℝ) * Fintype.card T) :
    ∑ i : Fin 3, two β p e h (p (Pi.single i 1)) ≤
      ∑ i : Fin 3, two β p e 0 (p (Pi.single i 1)) +
        6 * Real.sqrt (C * level β p e h) * h^(1/6:ℝ) := by
  let V : ℝ := Fintype.card T
  have hV : 0 < V := Nat.cast_pos.mpr Fintype.card_pos
  let D := Real.sqrt (C * level β p e h)
  let G (s : ℝ) := mean (tilt β p e s) (torusEnergy p) / V - 6 * D * s^(1/6:ℝ)
  have hG (s : ℝ) (hs : 0 < s) : HasDerivAt G
      (covariance (tilt β p e s) (torusEnergy p) (total e) / V - D * s^(-(5/6):ℝ)) s := by
    refine (((energy_deriv p s).div_const V).sub
      ((Real.hasDerivAt_rpow_const (p := (1/6:ℝ)) (Or.inl hs.ne')).const_mul
        (6 * D))).congr_deriv ?_
    rw [show (1/6:ℝ) - 1 = -(5/6) by norm_num]
    ring
  have hc : ContinuousOn G (Set.Icc 0 h) := by
    refine Continuous.continuousOn (Continuous.sub ?_ ?_)
    · exact (continuous_iff_continuousAt.mpr fun s => (energy_deriv p s).continuousAt).div_const V
    · exact continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have hanti : AntitoneOn G (Set.Icc 0 h) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 h) hc (fun s hs => ?_) fun s hs => ?_ <;>
      rw [interior_Icc] at hs
    · exact (hG s hs.1).differentiableAt.differentiableWithinAt
    rw [(hG s hs.1).deriv, sub_nonpos, div_le_iff₀ hV, mul_comm]
    exact (le_abs_self _).trans (abs_mixed_le p hβ ha hs.1 hC (level_mono p β e hs.2.le)
      (hv s hs.1 (hs.2.le.trans h1)))
  have hle := hanti (Set.left_mem_Icc.mpr hh.le) (Set.right_mem_Icc.mpr hh.le) hh.le
  have hz : (0:ℝ)^(1/6:ℝ) = 0 := Real.zero_rpow (by norm_num)
  simp only [G, mean_energy, hz, mul_zero, sub_zero] at hle
  rw [mul_div_cancel_left₀ _ hV.ne', mul_div_cancel_left₀ _ hV.ne'] at hle
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature
end
