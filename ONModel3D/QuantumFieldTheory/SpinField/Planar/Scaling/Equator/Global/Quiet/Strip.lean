module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Strip.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Strip.Tail
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Dyadic summation at both ends of a smooth band with quadratic contact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Strip

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder
open Real

private theorem iterate {X α δ C D : ℝ} {u : ℝ → ℝ}
    (hX : 0 < X) (hα : 0 < α) (hδ : 0 < δ) (hC : 0 ≤ C)
    (he : ∀ d, 0 < d → d ≤ X/2 → u d ≤ D*d)
    (hu : ∀ d, 0 < d → d ≤ X/2 → u d ≤
      u (d/2) + 2*C * (2*δ*d/X)^α) :
    u (X/2) ≤ 2*C/(1-(1/2:ℝ)^α) * δ^α := by
  let K := 2*C/(1-(1/2:ℝ)^α)
  have hc : 0 < 1-(1/2:ℝ)^α :=
    sub_pos.mpr (rpow_lt_one (by norm_num) (by norm_num) hα)
  have hk : 0 ≤ K := by unfold K; positivity
  have hk' : K * (1-(1/2:ℝ)^α) = 2*C := div_mul_cancel₀ _ hc.ne'
  have hi (n : ℕ) (d : ℝ) (hd : 0 < d) (hd' : d ≤ X/2) :
      u d - K * (2*δ*d/X)^α ≤ D*d*(1/2:ℝ)^n := by
    induction n generalizing d with
    | zero =>
      rw [pow_zero,mul_one]
      exact (sub_le_self _ (by positivity)).trans (he d hd hd')
    | succ n ih =>
      have ht := ih (d/2) (half_pos hd) ((half_le_self hd.le).trans hd')
      rw [show 2*δ*(d/2)/X = (2*δ*d/X)*(1/2) by ring,
        mul_rpow (by positivity) (by norm_num : (0:ℝ) ≤ 1/2)] at ht
      have hl := hu d hd hd'
      rw [← hk'] at hl
      rw [pow_succ]
      linarith only [ht,hl]
  have hc' := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (D*(X/2))
  rw [mul_zero] at hc'
  have ht := ge_of_tendsto hc' (.of_forall fun n => hi n (X/2) (half_pos hX) le_rfl)
  rw [show 2*δ*(X/2)/X = δ by field_simp] at ht
  exact sub_nonpos.mp ht

theorem bound {S : Finset Sweep.Site → ℝ} {M α : ℝ} (hs : StripEntropy S M)
    (he : ExteriorMonotone S) (hα : 0 < α) (h : Estimate S .curved α) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ {X : ℝ} {f g : ℝ → ℝ},
      0 < X → Smooth X f → Smooth X g → (∀ x ∈ Icc 0 X, f x ≤ g x) →
      (∀ x ∈ Icc 0 X, g x-f x ≤ δ/X * min x (X-x)^2) →
      Arm.Buffer.price S (active X f g) (lower X f) (upper X g) ≤ C := by
  obtain ⟨δ,C,hδ,hC,hc⟩ := shells hs he h
  have hd : 0 < 1-(1/2:ℝ)^α :=
    sub_pos.mpr (rpow_lt_one (by norm_num) (by norm_num) hα)
  refine ⟨δ,2*C/(1-(1/2:ℝ)^α) * δ^α,hδ,by positivity,?_⟩
  intro X f g hX hf hg ho ht
  let u (d : ℝ) := bill S X f g 0 d + bill S X f g (X-d) X
  have hsum : bill S X f g 0 X = u (X/2) := by
    rw [split S ho (half_pos hX).le (half_le_self hX.le)]
    simp only [u,sub_half]
  rw [← bill_eq S ho,hsum]
  refine iterate (D := 2*(64*X*M)) hX hα hδ hC ?_ ?_
  · intro d hd _
    have hl := terminal (a := 0) hs.site hX hf hg hd
    have hr := terminal hs.site hX hf hg (sub_lt_self X hd)
    unfold u
    linarith only [hl,hr]
  intro d hd hd'
  have hl := hc (a := d/2) hX hf hg ho ht (half_pos hd) (by linarith) (.inl rfl)
  have hr := hc (a := X-d) hX hf hg ho ht (half_pos hd) (by linarith)
    (.inr (by ring))
  rw [show d/2+d/2 = d by ring] at hl
  rw [show X-d+d/2 = X-d/2 by ring] at hr
  rw [show 4*δ*(d/2)/X = 2*δ*d/X by ring] at hl hr
  unfold u
  rw [split S ho (half_pos hd).le (half_le_self hd.le),
    split S ho (show X-d ≤ X-d/2 by linarith) (sub_le_self X (half_pos hd).le)]
  linarith only [hl,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Strip
end
