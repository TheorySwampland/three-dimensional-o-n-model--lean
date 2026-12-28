module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Both
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Reroot

/-! # A single mirror for the original unsmoothed increment -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid (Law)
open Displacement
open Displacement renaming central → derivative
open Shell (mirror)

variable {ν : Law} {X E : Observable} {W : Site → Observable} {w r k s : ℕ}
    {m t M q p γ c K J H e ε : ℝ}

def mirrorCost (J K H e : ℝ) : ℝ :=
  (J + shiftCost Displacement.cost e * K) * H

/-- At the half-distance mirror the original power can be weakened
and the starting radius can be enlarged in a single step. -/
private theorem ratio_le (hw : 0 < w) (hr : 20*w ≤ r) (hs : 2*r ≤ s)
    (hε : 0 < ε) (he : ε ≤ e) :
    ((w:ℝ) / (s/2:ℕ)) ^ (3+e) ≤ ((r:ℝ) / s) ^ (3+ε) := by
  have hh : 0 < s/2 := by omega
  have hq : (w:ℝ) / (s/2:ℕ) ≤ 1 :=
    (div_le_one (by positivity)).mpr (Nat.cast_le.mpr (by omega))
  refine (Real.rpow_le_rpow_of_exponent_ge (by positivity) hq
    (add_le_add_right he 3)).trans (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
  have hs' : 0 < s := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₀ : 3 * w ≤ r := by omega
  have h₁ : s ≤ 3 * (s/2) := by omega
  exact_mod_cast (Nat.mul_le_mul_left w h₁).trans
    ((by ring : w * (3 * (s/2)) = (3*w)*(s/2)).trans_le (Nat.mul_le_mul_right _ h₀))

theorem raw_mirror (hν : IsFreeBoundaryState betaChi ν)
    (hJ : 0 < J) (hb : Wall ν J) (hK : 0 < K) (hH : 0 < H)
    (hε : 0 < ε) (he : ε ≤ e) (hp : p ≤ q) (hq : 0 ≤ q)
    (hm : 0 < m) (ht : 0 < t) (hM : 1 ≤ M)
    (hw : 0 < w) (hr : 20*w ≤ r) (hr' : 2*(k*w) ≤ r) (hs : 2*r ≤ s)
    (hcut : Real.exp (-(c * M^γ)) ≤ t^4)
    (hx : Rerooted ν w X E W (H * (m*t)⁻¹^3 * Real.exp (-(c * M^γ))))
    (hy : MomentDecay ν w W k e (K * (H * (m*t)⁻¹^3 * M^p))) :
    mirror ν X (s/2) ≤ mirrorCost J K H e * intensity m t M q *
      (t^4 + (r/(s:ℝ))^(3+ε)) := by
  have hM' := zero_lt_one.trans_le hM
  have hd := shiftCost_pos cost_pos e
  have hf := hx.mirror hy (by positivity) (hε.trans_le he) hν hJ hb hw
    (by omega : 8*w < s/2) (by omega)
  have hratio := ratio_le hw hr hs hε he
  have hu := Real.rpow_le_rpow_of_exponent_le hM hp
  have hz : Real.exp (-(c * M^γ)) ≤ M^q * t^4 :=
    hcut.trans (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hM hq))
  unfold mirrorCost intensity
  rw [mul_add]
  refine hf.trans (add_le_add ?_ ?_)
  · refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ H * (m*t)⁻¹^3)) hJ.le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity :
        0 ≤ shiftCost Displacement.cost e * K)) hH.le) (by positivity)) (by positivity))
    exact le_of_eq (by ring)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ H * (m*t)⁻¹^3)) hK.le)
      hd.le) hratio (by positivity) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hJ.le) hH.le) (by positivity)) (by positivity))
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
