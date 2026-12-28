module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import Mathlib.Tactic.Positivity

/-! A uniform conversion of hits to time on an actual finite graph
whose interior still has unit radii. For each dyadic radius the
box exhaustion is chosen independently of the remaining radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (boxSum_pos free_at_chi)
open Current.Twist.Row.Aperture.Time (Budget squares chain weakHit)
open Record.Contact (TimeBound)

theorem budget (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ ∀ i : ℕ, ∀ᶠ N : ℕ in atTop, Budget N i K := by
  obtain ⟨l,hl,K,W,_,_,h⟩ := Thermal.Length.Remote.peaks ht
  obtain ⟨D,hD,hr⟩ := (h.sources 0).roots hl
  obtain ⟨B,hB,hb⟩ := Mesh.regular free_at_chi ht
  have hu : ∀ j, NonGaussian.Charge.Regular (Thermal.Length.X betaChi)
      (1+1/16) (max 1 B) (2^j) := by
    intro j r hr' hR
    have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr'
    have hh := Real.rpow_le_rpow_of_exponent_ge
      (by positivity : 0 < (r:ℝ)/(↑(2^j:ℕ):ℝ))
      ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr hR))
      (by norm_num : (1:ℝ)+1/16 ≤ 3/2)
    exact (hb _ r hr' hR).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right ..) hh (by positivity) (hB.le.trans (le_max_right ..)))
      (boxSum_pos free_at_chi _).le)
  obtain ⟨L,_,C,hC,hs⟩ := squares hl hD.le hr (by norm_num : (0:ℝ) < 1/16)
    (by norm_num) (le_max_left ..) hu
  exact chain hC hs

theorem time_bound {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ TimeBound ν 11 K := by
  rw [free_unique hν free_at_chi]
  obtain ⟨K,hK,h⟩ := budget ht
  exact ⟨2*K,by positivity,fun i => (h i).mono fun N hN => weakHit hK hN⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
