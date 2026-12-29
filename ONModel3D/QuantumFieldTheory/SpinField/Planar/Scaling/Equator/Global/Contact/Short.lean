module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Increment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform control for a finite pair of arms and for the excess
obtained by sending the opposite arm to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open Set MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot
open Rim.Move (Pull)

variable {S : Finset Sweep.Site → ℝ} {M α C p₀ K r v w δ : ℝ}

def Short (S : Finset Sweep.Site → ℝ) (α δ K : ℝ) : Prop :=
  ∀ {r v w : ℝ}, 0 < r → 0 < v → v ≤ δ → 0 ≤ w →
    contact S r (v*r) (w*r) ≤ K*v^α*(1+|Real.log v|)

theorem short_of (hs : StripEntropy S M) (he : ExteriorMonotone S)
    (hf : Inner.FlipInvariant S) (hα : 0 < α) (h : Shoulder.Estimate S .curved α) :
    ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ K ∧ Short S α δ K := by
  obtain ⟨p₀,C,hp₀,hC,hl⟩ := local_of h
  have hfac := Shell.factor_nonneg hC hα
  refine ⟨min (1/10000000) (p₀/2560), C*2560^α + Shell.factor C α,
    by positivity, (min_le_left ..).trans (by norm_num),by positivity,?_⟩
  intro r v w hr hv hvu hw
  obtain ⟨hv₀,hv₁⟩ := le_min_iff.mp hvu
  have hp : 2560*v ≤ p₀ := by linarith only [hv₁]
  have hm := Middle.estimate hs he hl hr hv (by linarith only [hv₀]) hp w
  have hd := (Shell.bounds hs he hf hl hC hα hr hv hw (d := 24/25)
    (by norm_num) le_rfl ((min_le_left ..).trans hv₀)
    ((mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)).trans hp)).2
      (by linarith only [hv₀])
  have hvp := mul_nonneg hv.le hr.le
  have hwp := mul_nonneg hw hr.le
  rw [contact_eq_defect hs.translate r hvp hwp,add_comm (v*r) (w*r),
    add_comm (excess ..),← contact_eq_defect hs.translate r hwp hvp,
    contact_split S r v w (24/25)]
  have hm' := le_mul_of_one_le_right
    (show 0 ≤ C*(2560*v)^α by positivity)
    (le_add_of_nonneg_right (abs_nonneg (Real.log v)))
  refine (add_le_add (hm.trans hm') hd).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2560) hv.le]
  ring

theorem Short.excess_le (h : Short S α δ K) (hs : StripEntropy S M)
    (hr : 0 < r) (hv : 0 < v) (hu : v ≤ δ) :
    excess S r (v*r) ≤ K*v^α*(1+|Real.log v|) := by
  apply le_of_tendsto (tendsto_contact hs.submod hs.translate hs.nonneg r (mul_pos hv hr).le)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu'
  simpa only [div_mul_cancel₀ _ hr.ne'] using h hr hv hu (div_nonneg hu' hr.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end
