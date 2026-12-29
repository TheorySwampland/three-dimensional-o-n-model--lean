module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Fold.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Fold.Input

/-!
# The displacement error for a fixed enlargement
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open Displacement.Odd

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}

open Mesh.Grid (centered)

variable {a b l R : ℕ} {p K B : ℝ}

private theorem numerator_bound {u v : ℕ} (hu : u ≤ v) (s : ℕ)
    (hp : 0 < p) (hB : 0 < B) :
    B * ((u:ℝ)/s)^p ≤ B * ((v:ℝ)/s)^p :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (by exact_mod_cast hu) (Nat.cast_nonneg s)) hp.le) hB.le

theorem loss (hν : Row β ν) (h : Costs β ν n r p K B)
    (hp : 0 < p) (hB : 0 < B) (hr : 1 ≤ r) (hl : 2*r ≤ l) (hR : r+l ≤ R)
    (hs : 8*R ≤ s) (ha : a ≤ n) (hb : b ≤ n) :
    mirror ν (skew (pair ν r r (2*a) (2*b))) s ≤
      mirror ν (skew (separated ν r l a b)) s +
      (4*(1+fee n 1)) * (3*rate*R/s) * (B * ((R:ℝ)/((s/2:ℕ):ℝ))^p) := by
  let E := B * ((R:ℝ)/((s/2:ℕ):ℝ))^p
  have hE : 0 ≤ E := by unfold E; positivity
  have hX := (h.single 0 a ha (s/2) (by omega)).trans
    (numerator_bound (by omega : r ≤ R) _ hp hB)
  have hY := (h.single 1 b hb (s/2) (by omega)).trans
    (numerator_bound (by omega : r ≤ R) _ hp hB)
  have hL := (h.product a b ha hb l (s/2) (by omega)).trans
    (numerator_bound hR _ hp hB)
  have hS := (h.product a b ha hb r (s/2) (by omega)).trans
    (numerator_bound (by omega : r+r ≤ R) _ hp hB)
  have hc := separation_cost hν hr (by omega : 8*(r+l) ≤ s) ha hb hX hY
  have hw := move_cost hν (by omega : r ≤ l-r) (by omega : 8*(r+(l-r+r)) ≤ s)
    (by omega) a b
  rw [Nat.sub_add_cancel (by omega : r ≤ l)] at hw
  have ht := rate_pos
  have ht' := fee_pos n 1
  have he {u : ℕ} (hu : u ≤ R) {z : ℝ} (hz : 0 ≤ z) (hg : z ≤ E) :
      3*rate*u/s * z ≤ 3*rate*R/s * E := by
    refine mul_le_mul ?_ hg hz (by positivity)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hu : (u:ℝ) ≤ R) (by positivity)) (by positivity)
  have h₁ := he (by omega : r ≤ R) (mirror_nonneg ..) hL
  have h₂ := he (by omega : l ≤ R) (mirror_nonneg ..) hS
  have h₃ := mul_le_mul_of_nonneg_left (he (by omega : l ≤ R) hE le_rfl) ht'.le
  unfold E at h₁ h₂ h₃
  linarith only [hw, hc, h₁, h₂, h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold
end
