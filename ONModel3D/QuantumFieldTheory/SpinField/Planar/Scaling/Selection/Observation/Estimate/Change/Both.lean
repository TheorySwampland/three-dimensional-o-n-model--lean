module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Difference

/-! # One transfer bound for the tensor and its derivative -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid (Law)
open Displacement
open Displacement renaming central → derivative
open Shell (mirror)

variable {ν : Law} {X : Observable} {w r L : ℕ} {m t M q ε D T K F H : ℝ}

def pairCost (F D K H : ℝ) : ℝ := F * ((48*K + 2*(4*stepCost*H)) * D^16)

/-- The same transfer applies to the observable divided by the final
wall radius. Its mirror cost is at most the derivative allowance. -/
theorem both (hν : IsFreeBoundaryState betaChi ν)
    (hm : 0 < m) (ht : 0 < t) (ht' : t ≤ 1) (hM : 1 ≤ M)
    (hD : 1 ≤ D) (hT : 1 ≤ T) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hF : 0 ≤ F)
    (hw : m*t ≤ w) (hr : 2*w < r) (hr' : (r:ℝ) ≤ D * (m * t * M))
    (hL : 2*r ≤ L) (h₁ : (L:ℝ) ≤ T*m) (h₂ : m ≤ T*L)
    (ha : t ^ ε * M ^ (q+16) ≤ t^(ε/2))
    (htr : TransferAt ν F r) (hx : InBox ν (2*w) X)
    (hi : prediction X r ≤ 4 * (K * intensity m t M q))
    (hg : prediction (derivative 0 X) r ≤ 48 * (K * intensity m t M q) / (m * t^8))
    (hs : ∀ s : ℕ, 2*r ≤ s → mirror ν X (s/2) ≤
      H * intensity m t M q * (t^4 + (r / (s:ℝ))^(3+ε))) :
    (L:ℝ)^3 * prediction X L ≤ pairCost F D K H * T^27 * t^(ε/2) ∧
    (L:ℝ)^4 * prediction (derivative 0 X) L ≤ pairCost F D K H * T^27 * t^(ε/2) := by
  have hstep := stepCost_pos
  have hr₀ : 0 < r := by omega
  have hm₀ : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  have hM' := zero_lt_one.trans_le hM
  have hI : 0 ≤ intensity m t M q := by unfold intensity; positivity
  have hl (Y : Observable) := transfer (X := Y) hm ht ht' hM hD hT hε hε'
    (by positivity : 0 ≤ 48*K) (by positivity : 0 ≤ 4*stepCost*H) hF
    hr₀ hr' hL h₁ h₂ ha htr
  constructor
  · have he : (L:ℝ)^3 * prediction X L =
        (L:ℝ)^4 * prediction ((L:ℝ)⁻¹ • X) L := by
      rw [prediction_smul, abs_of_pos (by positivity : 0 < (L:ℝ)⁻¹)]
      field_simp
    rw [he]
    refine hl _ (InBox.enlarge (hx.smul _) hr.le) ?_ ?_
    · have hmin : m*t^8 ≤ L :=
        (mul_le_mul_of_nonneg_left (pow_le_of_le_one ht.le ht' (by decide : 8 ≠ 0)) hm.le).trans
          (hw.trans (Nat.cast_le.mpr (by omega)))
      rw [prediction_smul,abs_of_pos (by positivity),← div_eq_inv_mul]
      refine div_le_div₀ (by positivity) (hi.trans ?_) (by positivity) hmin
      rw [← mul_assoc]
      gcongr
      norm_num
    intro s h₁' h₂'
    have he' := (mirror_antitone hν hx (by omega : 2*w ≤ s/2)
      (by omega : s/2 ≤ s)).trans (hs _ h₁')
    have hstep' := stepCost_one
    rw [Shell.mirror_smul,abs_of_pos (by positivity),← div_eq_inv_mul,div_mul_eq_mul_div]
    refine div_le_div₀ (by positivity) (he'.trans ?_)
      (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr h₂')
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hH (by linarith)) hI) (by positivity)
  · exact hl _ ((hx.central hν 0).enlarge hr) (by simpa only [mul_assoc] using hg)
      fun s h₁' _ => gradient_mirror hν (hx.enlarge hr.le) hr₀ h₁' (hs s h₁')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
