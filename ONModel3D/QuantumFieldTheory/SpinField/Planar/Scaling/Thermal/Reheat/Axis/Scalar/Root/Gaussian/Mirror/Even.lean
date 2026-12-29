module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Bill

/-! Strictly more than one power in the centered scalar channel,
even after summing over all possible displacements of a mark. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root
open Contact (ScalarTest project project_continuous project_depends)
open Displacement (axis InBox)
open Shell (mirror mirror_nonneg)
open QFTInfra.LatticeMaximalCorrelation (Normal)

local notation "Ω" => SpinConfiguration 2

variable {b : Length.Band} {X : Observable} {r s : ℕ} {δ K : ℝ}

theorem even_le (h : Contact.Neutral.Decay δ K) (hd : 0 ≤ δ) (hK : 0 ≤ K)
    (hr : 1 ≤ r) (hs : r < s) (hx : ScalarTest (box r) X)
    (hz : (∫ σ, X σ ∂(XY.freeState b).toMeasure) = 0) :
    mirror (XY.freeState b) X s ≤
      K * 2 ^ δ * ((r : ℝ) / s) ^ δ * lpNorm X 4 (XY.freeState b).toMeasure := by
  have hs₁ : r ≤ s-1 := by omega
  have hx' : ScalarTest (move 0 (box r)) X := by rw [Infrared.Panel.White.Tower.centered]; exact hx
  have h₁ := h.centered b 0 hr hs₁ hx' hz (Gaussian.Update.fourth hx.continuous).symm.le
  rw [Infrared.Panel.White.Tower.centered] at h₁
  have h₂ := square_project b (by omega : s-1 < s) hx.continuous
    (hx.support.mono (Finset.coe_subset.mpr (Cut.box_subset hs₁)))
  have hl : 0 ≤ lpNorm X 4 (XY.freeState b).toMeasure := lpNorm_nonneg
  refine (le_of_sq_le_sq (h₂.trans h₁) (by positivity)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hl
  rw [mul_assoc K,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hd) hK
  rw [← mul_div_assoc,div_le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < s-1))
    (Nat.cast_pos.mpr (by omega : 0 < s))]
  have h₃ : (s:ℝ) ≤ 2*(s-1:ℕ) := by exact_mod_cast (show s ≤ 2*(s-1) by omega)
  exact (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg r)).trans_eq (by ring)

theorem even_sum (h : Contact.Neutral.Decay δ K) (hd : 0 ≤ δ) (hK : 0 ≤ K)
    (hr : 1 ≤ r) (hs : r < s)
    {V : Site → Observable} {p : ℕ} {L A : ℝ} (hv : Gaussian.Update.ArrayBound b r V p L)
    (ha : ∑ u ∈ box r, lpNorm (V u) 4 (XY.freeState b).toMeasure ≤ A) :
    (∑ u ∈ box r, mirror (XY.freeState b) (V u) s) ≤
      K * 2 ^ δ * ((r : ℝ) / s) ^ δ * A := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun u hu =>
    even_le h hd hK hr hs (hv.localize u hu) (hv.centered u hu)

theorem array_decay :
    ∃ δ K : ℝ, 1 < δ ∧ δ < 3/2 ∧ 0 < K ∧
      ∀ {d : Design} {a : Spacing} {j : ℕ} {N : Nets}, d.Pair a j N →
        ∀ (b : Length.Band) (c : Part) (s : ℕ), 2*N.reach < s →
          (∑ u ∈ box (2*N.reach), mirror (XY.freeState b) (d.increment N b c u) s) ≤
            K * ((↑(2*N.reach : ℕ) : ℝ) / s) ^ δ *
              (d.arrayCost 4 * (Design.span a (j+1))⁻¹ ^ 3 * d.trim (j+1)^27) := by
  obtain ⟨δ,K,hδ,hδ',hk,h⟩ := Contact.Neutral.decay
  refine ⟨δ,K * 2 ^ δ,hδ,hδ',by positivity,?_⟩
  intro d a j N hp b c s hs
  have ht := hp.reach_pos
  exact even_sum h (zero_le_one.trans hδ.le) (zero_le_one.trans hk) (by omega : 1 ≤ 2*N.reach)
    hs (hp.increment_bound b c (by decide : 1 ≤ 4)) (hp.sum_cost b c (Or.inl rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror
