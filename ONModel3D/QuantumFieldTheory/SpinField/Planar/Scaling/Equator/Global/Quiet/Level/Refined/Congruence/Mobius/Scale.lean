module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Mobius.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Path.Definition
public import Mathlib.Tactic.FieldSimp

/-! Latitude normalization gives small real parameters uniformly over the belt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Mobius

open Metric Real Set
open scoped ComplexConjugate Topology Pointwise

variable {a b k r s t θ α : ℝ} {z w c d : ℂ}

open Latitude (belt widths)

theorem normalize (hk : k ∈ Icc (19/10:ℝ) (24/10)) (ha : |α| ≤ 1/100000) :
    ∃ a b, Small a b ∧ normal k (Path.tip α) = map a b := by
  let t := tan (α/2)
  have ht : |t| ≤ 1/10000 := Path.tan_bound ha
  have hp : 0 < k := lt_of_lt_of_le (by norm_num) hk.1
  refine ⟨2*t/k,t*k/2,⟨?_,?_⟩,?_⟩
  · rw [abs_div,abs_of_pos hp,abs_mul,abs_of_pos two_pos,div_le_iff₀ hp]
    linarith only [ht,hk.1]
  · rw [abs_div,abs_mul,abs_of_pos hp,abs_of_pos (show (0:ℝ) < 2 from two_pos)]
    linarith only [mul_le_mul ht hk.2 hp.le (by norm_num)]
  funext z
  change k⁻¹ • ((k • z + 2 * (t : ℂ))/(1 - (t:ℂ)*(k • z)/2)) =
    map (2*t/k) (t*k/2) z
  rw [Complex.real_smul,Complex.real_smul,map,Complex.ofReal_inv,Complex.ofReal_div,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat,← mul_div_assoc]
  congr 1
  · have h₀ := Complex.ofReal_ne_zero.mpr hp.ne'
    field_simp
  ring

theorem chart (ht : θ ∈ belt) (hr : r ∈ widths) (ha : |α| ≤ 1/100000) :
    OpenChart (normal (Level.orbit (θ,r)) (Path.tip α)) := by
  obtain ⟨a,b,h,he⟩ := normalize (size_orbit ht hr) ha
  rw [he]
  exact openChart h

theorem sleeve (ht : θ ∈ belt) (ha : |α| ≤ 1/100000) :
    Sleeve (fun r => normal (Level.orbit (θ,r)) (Path.tip α) '' pattern θ r) :=
  nested ht (fun _ hr => normalize (size_orbit ht hr) ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Mobius
end
