module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Recurrence.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Recurrence.Window
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.CutBound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Far

/-! From a moment estimate in the returning law to a relative error
for the point reading in the original law. The test widths may depend
on the actual configuration after the return radius has been fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Recurrence

open Critical Collision Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (IsUnitBumpAt unitBumpTest isUnitBumpAt_unitBumpTest)
open Infrared (resize zoom)
open Reheat (profile)

variable {k : ℕ} {r δ ε b : ℝ} {P : FieldLaw 2} {x y : Point 2}

private theorem test_at (hr : 0 < r) (hδ : 0 < δ) {ρ : ℝ} (hρ : 0 < ρ)
    {a : Point 2} (ha : dist a (r • x) < r * (δ / 2)) :
    ∃ f : RealTest, IsUnitBumpAt f x δ ∧ IsUnitBumpAt (resize f r) a ρ := by
  let s := min (δ / 2) (ρ / r)
  have hs : 0 < s := lt_min (half_pos hδ) (div_pos hρ hr)
  have hf := isUnitBumpAt_unitBumpTest (r⁻¹ • a) s hs
  have hb := resize_bump hf hr
  rw [smul_inv_smul₀ hr.ne'] at hb
  exact ⟨_, Rotation.recenter hf
    ((add_le_add (Cloud.unscale_near hr ha).le (min_le_left _ _)).trans_eq (add_halves δ)),
    hb.mono ((le_div_iff₀' hr).mp (min_le_right _ _))⟩

theorem relative {A : ℝ} {X Y : Fin k → Point 2}
    (h₁ : 0 < profile P 1) (hr : 0 < r) (hp : 0 < profile P r) (hδ : 0 < δ) (he : 0 < ε)
    (hw : ∀ f g : Fin k → RealTest, (∀ i, IsUnitBumpAt (f i) x δ) →
      (∀ i, IsUnitBumpAt (g i) y δ) →
      dist (moment (zoom P (profile P) r) (List.ofFn f) (List.ofFn g)) (b : ℂ) < ε / 2)
    (hX : ∀ i, dist (X i) (r • x) < r * (δ / 2))
    (hY : ∀ i, dist (Y i) (r • y) < r * (δ / 2))
    (ha : ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ f g : Fin k → RealTest, (∀ i, IsUnitBumpAt (f i) (X i) ρ) →
        (∀ i, IsUnitBumpAt (g i) (Y i) ρ) →
        dist (moment (normalized P) (List.ofFn f) (List.ofFn g)) (A : ℂ) < η) :
    |A - ((profile P 1)⁻¹ * profile P r) ^ k * b| ≤
      ((profile P 1)⁻¹ * profile P r) ^ k * ε := by
  let C := ((profile P 1)⁻¹ * profile P r) ^ k
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨ρ, hρ, hclose⟩ := ha _ (mul_pos hc (half_pos he))
  choose f hf hF using fun i => test_at hr hδ hρ (hX i)
  choose g hg hG using fun i => test_at hr hδ hρ (hY i)
  have hv := hclose _ _ hF hG
  rw [moment_zoom h₁ hr hp, dist_comm] at hv
  have hu : dist ((C : ℂ) * moment (zoom P (profile P) r) (List.ofFn f) (List.ofFn g))
      ((C : ℂ) * b) < C * (ε / 2) := by
    rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
      ← dist_eq_norm]
    exact mul_lt_mul_of_pos_left (hw f g hf hg) hc
  have h := (dist_triangle _ _ _).trans_lt (add_lt_add hv hu)
  rw [← mul_add, add_halves, ← Complex.ofReal_mul, dist_eq_norm, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  exact h.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Recurrence
