module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Size

/-! The initial term in the wall estimate loses the fourth power of
the support radius. The average radius contains eight powers of the
report fraction, enough to absorb the second term as well. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction Filter
open Mesh (depth Parameters)
open Response.Root (Scale)
open Equator.Peak.Wall (terminal)
open Speed (error)

variable {n l L : ℕ} {A h C D : ℝ}

private theorem initial (s : Scale n A h) (hh : h ≤ 1) (hD : 0 < D)
    (hn : L ≤ n) (hl : (l:ℝ) ≤ n*h^8) :
    let r := reportBox n A h
    let M := depth A h
    let B := D * ((n:ℝ)*h)⁻¹^3 * M^24
    (r:ℝ)^4 * B + (L:ℝ)^3 * l * B ≤
      (n:ℝ) * ((103^4 + 1) * D * (h * M^28)) := by
  intro r M B
  have ht := s.positive
  have hu := s.spacing
  have hm : 1 ≤ M := s.depth
  have hm' : 0 < M := zero_lt_one.trans_le hm
  have hb : 0 ≤ B := by unfold B; positivity
  have h₁ : (r:ℝ)^4 * B ≤ 103^4 * n * D * (h * M^28) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (report_bounds s).2 4) hb).trans_eq ?_
    unfold B M Response.Local.width
    field_simp
  have h₂ : (L:ℝ)^3 * l * B ≤ n * D * (h * M^28) := by
    calc
      _ ≤ (n:ℝ)^3 * (n*h^8) * B := by gcongr
      _ = n * D * (h^5 * M^24) := by unfold B; field_simp
      _ ≤ _ := by
        have hL := pow_le_of_le_one hu.le hh (by norm_num : (5:ℕ) ≠ 0)
        gcongr
        norm_num
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem scaled_transfer (s : Scale n A h) (hh : h ≤ 1) (hD : 0 < D) (hC : 0 < C)
    (hL : 1 ≤ L) (hn : L ≤ n) (hl : (l:ℝ) ≤ n*h^8) {X Y : Observable}
    (hb : (L:ℝ)^4 * prediction X L ≤ (L:ℝ)^4 * prediction Y L +
      C * ((reportBox n A h:ℝ)^4 * (D * ((n:ℝ)*h)⁻¹^3 * depth A h^24) +
        (L:ℝ)^3 * l * (D * ((n:ℝ)*h)⁻¹^3 * depth A h^24))) :
    (L:ℝ)^3 * prediction X L ≤ (L:ℝ)^3 * prediction Y L +
      C * (103^4 + 1) * D * ((n:ℝ) / L) * (h * depth A h ^ 28) := by
  have hL' := Nat.cast_pos (α := ℝ) |>.mpr (show 0 < L from hL)
  apply le_of_mul_le_mul_left _ hL'
  rw [← mul_assoc,← pow_succ']
  refine hb.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (initial s hh hD hn hl) hC.le)).trans_eq ?_)
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
