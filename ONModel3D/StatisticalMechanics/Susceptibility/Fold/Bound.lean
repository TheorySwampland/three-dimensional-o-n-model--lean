module

public import ONModel3D.StatisticalMechanics.Susceptibility.Fold.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Face
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold

/-! The disordered two-point estimate from the folded face tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Fold

open QuantumFieldTheory.SpinField
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge.Prediction (Side)
open Planar.Scaling.Endpoint
open Planar.IntegerCharge.Growth.Stop (sink)
open Directional (adjacent)
open Mask (ν G pair)

open Filter

/-- The folded cut of a masked two-point function. The constant and
the threshold in the radius are independent of the retained sites. -/
theorem bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ S : Finset Site,
    Mask.pair S 0 (sink R) ≤ C * Mask.cost R S := by
  have hf : FaceBound ν := faceBound_of_comparison (PhaseDiagram.XY.freeState_free betaChi_pos.le)
    Planar.Scaling.Endpoint.Fold.comparison
  let c := 3 * betaChi
  have hc : 0 < c := mul_pos (by norm_num) betaChi_pos
  have hK : 0 < c + 1 := by positivity
  refine ⟨(c + 1) * 2, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with R hR
  intro S
  let d := pair S 0 (sink R) / (c + 1)
  have hd (T : Site → ℝ) (h₀ : 0 ≤ T) (h₁ : T ≤ 1) (hz : ∀ x ∉ box R, T x = 0) :
      d ≤ G (sink R) * (1 - T 0) + ∑ x ∈ box R ∩ S, ∑ y ∈ adjacent x,
        inside R T x * (1 - T y) * G (sink R - y) := by
    apply (div_le_iff₀' hK).mpr
    refine (cut hR S h₀ h₁ hz).trans ?_
    have hs : 0 ≤ ∑ x ∈ box R ∩ S, ∑ y ∈ adjacent x,
        inside R T x * (1 - T y) * G (sink R - y) :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (inside_nonneg _ _ _) (sub_nonneg.mpr (h₁ y))) (G_nonneg _)
    have ht : 0 ≤ G (sink R) * (1 - T 0) := mul_nonneg (G_nonneg _) (sub_nonneg.mpr (h₁ 0))
    linarith only [hs, mul_nonneg hc.le ht]
  let q (e : Side) := 2 * (G (sink R) * G (mirror R e 0) +
    ∑ x ∈ box R ∩ S, ∑ y ∈ adjacent x, Mask.edge R e x y)
  rw [mul_assoc, ← div_le_iff₀' hK, Mask.cost, Finset.mul_sum]
  change d ≤ ∑ e, q e
  by_contra! h
  let ε := (d - ∑ e, q e) / 6
  have hε : 0 < ε := div_pos (sub_pos.mpr h) (by norm_num)
  have hpair (e : Side) : ∃ t u, Admissible R e t ∧ Admissible R e u ∧
      loss R S t u < q e + ε := by
    by_contra! hbad
    exact (lt_add_of_pos_right (q e) hε).not_ge (two_copy hf e (q e + ε) hbad)
  choose t u ht hu hsmall using hpair
  have hlt := (product_cut d hd t u ht hu).trans_lt
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun e _ => hsmall e))
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    show Fintype.card Side = 6 by simp [Side]] at hlt
  norm_num only [Nat.cast_ofNat] at hlt
  dsimp only [ε] at hlt
  linarith only [hlt]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Fold
end
