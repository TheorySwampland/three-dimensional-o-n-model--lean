module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Test
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Angle
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Restriction
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Exchange

/-! Replace or perturb one color at a time under a product of two
sign laws, os/vector/patch.md, lines 41–45. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Amplitude (read direction profile)
open AxialComparison (otherBlock)
open Sign (Assignment)
open scoped unitInterval

variable {D T Λ B A : Finset Site} {β : ℝ} {ρ : Site → ℝ}

open Amplitude (prob prob_pos sum_prob)

variable {z y z' y' : Site → ℝ}

theorem abs_mean_diff {F G : Assignment D → ℝ} {M : ℝ}
    (h : ∀ b, |F b - G b| ≤ M) : |mean β D z F - mean β D z G| ≤ M := by
  unfold mean
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun b : Assignment D => M * prob β z b)
    (fun b _ => ?_)).trans_eq (by rw [← Finset.mul_sum, sum_prob, mul_one])
  rw [← sub_mul, abs_mul, abs_of_pos (prob_pos _ _ _)]
  exact mul_le_mul_of_nonneg_right (h b) (prob_pos _ _ _).le

def pairMean (β : ℝ) (D : Finset Site) (z y : Site → ℝ)
    (F : Assignment D → Assignment D → ℝ) : ℝ :=
  mean β D z fun b => mean β D y (F b)

theorem abs_pair_diff {F G : Assignment D → Assignment D → ℝ} {M : ℝ}
    (h : ∀ b c, |F b c - G b c| ≤ M) : |pairMean β D z y F - pairMean β D z y G| ≤ M :=
  abs_mean_diff fun b => abs_mean_diff (h b)

theorem pair_free (h : D ⊆ Λ) (hβ : 0 ≤ β)
    (hi : ∀ x ∈ Λ, 0 ≤ z x) (hb : ∀ x, |z x| ≤ 1)
    (hj : ∀ x ∈ Λ, 0 ≤ y x) (hc : ∀ x, |y x| ≤ 1) (hT : T ⊆ D)
    (F : Assignment D → Assignment D → ℝ)
    (hF : ∀ i : ↥D, ∀ b c b' c' : Assignment D, (∀ j, j ≠ i → b j = b' j ∧ c j = c' j) →
      |F b c - F b' c'| ≤ if i.val ∈ T then (2:ℝ) else 0) :
    |pairMean β Λ z y (fun b c => F (read h b) (read h c)) -
      pairMean β D (withExterior D z 0) (withExterior D y 0) F| ≤
      2 * ∑ x ∈ T, (plus β D z x + plus β D y x) := by
  rw [Finset.sum_add_distrib, mul_add, add_comm]
  refine (abs_sub_le _ (mean β Λ z (fun b =>
    mean β D (withExterior D y 0) (F (read h b)))) _).trans (add_le_add ?_ ?_)
  · refine abs_mean_diff fun b => restrict_free h hβ hj hc hT _ ?_
    exact fun i c c' e => hF i _ _ _ _ fun j hj => ⟨rfl,e j hj⟩
  · refine restrict_free h hβ hi hb hT
      (fun b => mean β D (withExterior D y 0) (F b)) ?_
    exact fun i b b' e => abs_mean_diff fun c => hF i _ _ _ _ fun j hj => ⟨e j hj,rfl⟩

theorem pair_oscillation (h : D ⊆ Λ) (hsep : ∀ x ∈ neighborhood D, x ∈ Λ → x ∈ D)
    (β : ℝ) (hz : ∀ x, |z x| ≤ 1) (hz' : ∀ x, |z' x| ≤ 1)
    (hy : ∀ x, |y x| ≤ 1) (hy' : ∀ x, |y' x| ≤ 1) {i : Site} (hi : i ∈ D)
    (he : ∀ x, x ≠ i → z x = z' x) (he' : ∀ x, x ≠ i → y x = y' x)
    (F : Assignment Λ → Assignment Λ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (ho : ∀ b c b' c' : Assignment Λ, (∀ j : ↥Λ, j.val ∉ D → b j = b' j ∧ c j = c' j) →
      |F b c - F b' c'| ≤ M) :
    |pairMean β Λ z y F - pairMean β Λ z' y' F| ≤
      12 * |β| * M * (|z i - z' i| + |y i - y' i|) := by
  rw [mul_add]
  refine (abs_sub_le _ (pairMean β Λ z' y F) _).trans (add_le_add ?_ ?_)
  · refine mean_oscillation h hsep β hz hz' hi he (fun b => mean β Λ y (F b)) hM ?_
    exact fun b b' e => abs_mean_diff fun c => ho _ _ _ _ fun j hj => ⟨e j hj,rfl⟩
  · refine abs_mean_diff fun b => mean_oscillation h hsep β hy hy' hi he' (F b) hM ?_
    exact fun c c' e => ho _ _ _ _ fun j hj => ⟨rfl,e j hj⟩

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
