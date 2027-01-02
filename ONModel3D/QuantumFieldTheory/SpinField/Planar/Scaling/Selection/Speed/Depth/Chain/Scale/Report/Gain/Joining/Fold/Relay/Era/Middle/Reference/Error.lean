module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Disturbance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Replace the same two-spin ratio at every retained arm. The coefficient sum is charged only for its actual length and the number of templates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference

open WordJet PowerSeries
open Relay.Era (recent)

variable {κ : Type} [Fintype κ]
    {k m j : ℕ} {A B D δ ρ E : ℝ} {Z P Y : Direction}

def cost (κ : Type) [Fintype κ] (k m : ℕ) (ρ A B D δ : ℝ) :=
  |(ρ^3)⁻¹| * (((k:ℝ)+1) * (m * (Fintype.card κ * (2*A*δ*B*D))))

theorem square (h : Paid k 1 A δ Z P) :
    testNorm k 1 (P^2-Z^2) ≤ 2*A*δ := by
  rw [show P^2-Z^2 = -((Z+P)*(Z-P)) by ring,map_neg_eq_map,two_mul]
  exact (map_mul_le_mul ..).trans (mul_le_mul
    ((map_add_le_add ..).trans (add_le_add h.1 h.2.1)) h.2.2 (apply_nonneg ..)
    (add_nonneg ((apply_nonneg ..).trans h.1) ((apply_nonneg ..).trans h.1)))

theorem difference (h : Paid k 1 A δ Z P) (hY : testNorm k 1 Y ≤ B) (hj : j ≤ k) :
    |coeff j (P^2*Y) - coeff j (Z^2*Y)| ≤ 2*A*δ*B := by
  rw [← map_sub,← sub_mul]
  have ht := (map_mul_le_mul (testNorm k 1) (P^2-Z^2) Y).trans
    (mul_le_mul (square h) hY (apply_nonneg ..) ((apply_nonneg ..).trans (square h)))
  refine le_trans ?_ ht
  simpa only [realNorm_eq,abs_one,one_pow,mul_one] using
    coeff_le_radius realNorm k (1:ℝ) hj ((P^2-Z^2)*Y)

theorem change (h : Paid k 1 A δ Z P) (hB : 0 ≤ B) (hD : 0 ≤ D)
    {V : ℕ → κ → ℕ → ℝ} {T : ℕ → κ → Direction}
    (ht : ∀ i < m, ∀ c, testNorm k 1 (T i c) ≤ B)
    (hv : ∀ i < m, ∀ c q, q ≤ k → |V (i+1) c q| ≤ D)
    (hy : ∀ q ≤ k, |coeff q Y - (ρ^3)⁻¹ *
      recent (fun i c a => coeff a (P^2*T i c)) V m q| ≤ E) :
    ∀ q ≤ k, |coeff q Y - (ρ^3)⁻¹ *
      recent (fun i c a => coeff a (Z^2*T i c)) V m q| ≤ E + cost κ k m ρ A B D δ := by
  intro q hq
  refine (abs_sub_le _ _ _).trans (add_le_add (hy q hq) ?_)
  rw [← mul_sub,abs_mul,cost]
  have hA := (apply_nonneg ..).trans h.1
  have hδ := (apply_nonneg ..).trans h.2.2
  exact mul_le_mul_of_nonneg_left
    (Density.Phase.disturbance (by positivity) hD hq
      (fun i hi c _ hr => difference h (ht i hi c) hr) hv) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
