module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Encode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Block.Quota

/-!
# Finite-rank compression from continuity of the covariance rows
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

namespace White

open Filter Matrix
open Gaussian (Table Frame)

open Block (row Partition)

def Rows (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ D : ℝ, 0 < D ∧ ∀ d : ℝ, 0 < d → ∃ n : ℕ, 0 < n ∧
    ∀ᶠ r : ℕ in atTop,
      let R := row ν.toMeasure (signal ν T r) (signal ν T r)
      (∀ i, (∑ j, R i j ^ 2) ≤ D / (r:ℝ)^3) ∧
      (∀ i k, i.2 = k.2 → i.1.val - k.1.val ∈ box (r/n) →
        (∑ j, (R i j - R k j)^2) ≤ d / (r:ℝ)^3)

private theorem total_budget {e D H : ℝ} {b m l : ℕ} (hr : 0 < r)
    (he : 0 < e) (hD : 0 < D) (hH : 0 < H)
    (h : m * D ≤ H * (e/2)) (hb : b ≤ 686*r^3)
    (hl : H * l ≤ m * (r:ℝ)^3) :
    b * (e / 1372 / (r:ℝ)^3) + l * (D / (r:ℝ)^3) ≤ e := by
  have hb' : (b:ℝ) ≤ 686 * (r:ℝ)^3 := by exact_mod_cast hb
  have h₁ := (mul_le_mul_of_nonneg_right hb'
    (by positivity : 0 ≤ e / 1372 / (r:ℝ)^3)).trans_eq
    (show 686 * (r:ℝ)^3 * (e/1372/(r:ℝ)^3) = e/2 by field_simp; ring)
  have h₂ : l * (D / (r:ℝ)^3) ≤ e/2 := by
    apply le_of_mul_le_mul_left _ hH
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ D / (r:ℝ)^3)).trans
      ((show m * (r:ℝ)^3 * (D / (r:ℝ)^3) = m*D by field_simp).trans_le h)
  exact (add_le_add h₁ h₂).trans_eq (add_halves _)

theorem Rows.compress (h : Rows ν) (hν : IsFreeBoundaryState betaChi ν) : Compress ν := by
  intro T a e hT ha he
  obtain ⟨D,hD,h'⟩ := h (a*T) (by positivity)
  obtain ⟨n,hn,hh⟩ := h' (e/1372) (by positivity)
  let H := (rows n * D) / (e/2) + 1
  have hH : 0 < H := by unfold H; positivity
  have hm : rows n * D ≤ H * (e/2) :=
    (div_le_iff₀ (half_pos he)).mp (le_add_of_nonneg_right zero_le_one)
  refine ⟨rows n,T * Real.sqrt (27*H),by positivity,?_⟩
  filter_upwards [hh,eventually_gt_atTop 0] with r hr hr'
  let P := Partition.choose (tag (r := r) n) ((r:ℝ)^3) H
  have hc (i : Index r) : color n (P.tag i) = i.2 := colored n i
  obtain ⟨W,hW⟩ := encode P (color n) hν hr' hT hH hc
    (Partition.small_entry _ (by positivity) hH)
  refine ⟨P.frame,W,hW,?_⟩
  refine (P.residual_bound (continuous_signal _ _ _) (by positivity : 0 ≤ e/1372/(r:ℝ)^3)
    hr.1 ?_).trans ?_
  · intro i k hik
    exact hr.2 i k ((hc i).symm.trans ((congrArg (color n) hik).trans (hc k))) (near hn hr' hik)
  · apply total_budget hr' he hD hH hm (index_card hr')
    simpa only [P,Fintype.card_fin] using Partition.missed
      (tag (r := r) n) (by positivity : 0 < (r:ℝ)^3) H

end White

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
