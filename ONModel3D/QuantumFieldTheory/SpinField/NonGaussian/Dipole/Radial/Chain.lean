module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Triangle.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The chain in `large-charge/radialcharge.md` (3). A third coordinate
can be chosen perpendicular to both selected axes. The two intermediate
sites share this coordinate and have one-norm at most twice the radius.
The same-sign triangle gives the chain estimate without division. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Radial

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (exists_dist_eq_coord)

/-- Both ends reach the indicated height on the same side of the origin. -/
def Common (m : ℕ) (a b : Site) : Prop :=
  ∃ i : Fin 3, ((m : ℤ) ≤ a i ∧ (m : ℤ) ≤ b i) ∨ (a i ≤ -(m : ℤ) ∧ b i ≤ -(m : ℤ))

private theorem reach {m : ℕ} {a : Site} (ha : (m : ℝ) ≤ ‖a‖) :
    ∃ (i : Fin 3) (t : ℤ), t.natAbs = m ∧
      (((m : ℤ) ≤ a i ∧ (m : ℤ) ≤ t) ∨ (a i ≤ -(m : ℤ) ∧ t ≤ -(m : ℤ))) := by
  obtain ⟨i, hi⟩ := exists_dist_eq_coord a 0
  rw [dist_zero_right, Pi.zero_apply, Int.cast_zero, sub_zero, ← Int.cast_abs,
    Int.abs_eq_natAbs, Int.cast_natCast] at hi
  have hm : m ≤ (a i).natAbs := Nat.cast_le.mp (ha.trans_eq hi)
  by_cases h : 0 ≤ a i
  · exact ⟨i, m, by simp, Or.inl ⟨by omega, le_rfl⟩⟩
  · exact ⟨i, -(m : ℤ), by simp, Or.inr ⟨by omega, le_rfl⟩⟩

private theorem single_norm (i : Fin 3) (t : ℤ) :
    ∑ j, ((Pi.single i t : Site) j).natAbs = t.natAbs := by
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem elbow_norm (i k : Fin 3) {t : ℤ} {m : ℕ} (ht : t.natAbs = m) :
    ∑ j, ((Pi.single i t + Pi.single k (m : ℤ) : Site) j).natAbs ≤ 2*m := by
  refine (Finset.sum_le_sum fun j _ => Int.natAbs_add_le _ _).trans ?_
  rw [Finset.sum_add_distrib, single_norm, single_norm, ht]
  simp [two_mul]

private theorem elbows {m : ℕ} {a b : Site} (ha : (m : ℝ) ≤ ‖a‖) (hb : (m : ℝ) ≤ ‖b‖) :
    ∃ u v : Site, Common m a u ∧ Common m u v ∧ Common m b v ∧
      (∑ j, (u j).natAbs) ≤ 2*m ∧ (∑ j, (v j).natAbs) ≤ 2*m := by
  obtain ⟨i, s, hs, hi⟩ := reach ha
  obtain ⟨j, t, ht, hj⟩ := reach hb
  have hthird : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    by_contra! h
    have := h 0
    have := h 1
    have := h 2
    omega
  obtain ⟨k, hki, hkj⟩ := hthird
  refine ⟨Pi.single i s + Pi.single k (m : ℤ), Pi.single j t + Pi.single k (m : ℤ),
    ⟨i, ?_⟩, ⟨k, Or.inl ?_⟩, ⟨j, ?_⟩, elbow_norm i k hs, elbow_norm j k ht⟩
  · simpa only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hki.symm, add_zero] using hi
  · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hki,
      Pi.single_eq_of_ne hkj, zero_add, le_refl, and_self]
  · simpa only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hkj.symm, add_zero] using hj

private theorem combine {a b c d h p e f g M : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d)
    (hM : 0 ≤ M) (had : a ≤ d) (hbc : b ≤ c)
    (ht : h*c ≤ e*b + p*a) (ht' : p*d ≤ g*c + f*b)
    (he : e ≤ M) (hf : f ≤ M) (hg : g ≤ M) : h ≤ 3*M := by
  have hp : p*d ≤ 2*M*c := by
    refine ht'.trans ((add_le_add (mul_le_mul_of_nonneg_right hg hc.le)
      (mul_le_mul hf hbc hb hM)).trans_eq ?_)
    ring
  apply le_of_mul_le_mul_right _ hd
  apply le_of_mul_le_mul_right _ hc
  calc
    h*d*c = h*c*d := by ring
    _ ≤ (e*b + p*a)*d := mul_le_mul_of_nonneg_right ht hd.le
    _ = (e*b)*d + (p*d)*a := by ring
    _ ≤ (M*c)*d + (2*M*c)*d := add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul he hbc hb hM) hd.le)
      (mul_le_mul hp had ha (by positivity))
    _ = 3*M*d*c := by ring

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem triangle (hν : IsFreeBoundaryState betaChi ν) (a b u : Site) :
    Bridge.fourPoint ν 0 0 a b * twoPoint ν u ≤
      Bridge.fourPoint ν 0 0 a u * twoPoint ν b +
      Bridge.fourPoint ν 0 0 b u * twoPoint ν a := by
  rw [free_unique hν Threshold.free_at_chi]
  exact Bridge.Arm.origin_triangle Threshold.betaChi_pos.le a b u

/-- Two applications of the triangle reduce arbitrary relative directions
to three common-coordinate estimates, also for opposite collinear ends. -/
theorem chain_le (hν : IsFreeBoundaryState betaChi ν)
    {m : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hlower : ∀ z : Site, (∑ j, (z j).natAbs) ≤ 2*m →
      Threshold.axial ν (2*m) ≤ twoPoint ν z)
    (hcommon : ∀ a b, Common m a b → Bridge.fourPoint ν 0 0 a b ≤ M)
    {a b : Site} (ha : (↑(2*m : ℕ) : ℝ) ≤ ‖a‖) (hb : (↑(2*m : ℕ) : ℝ) ≤ ‖b‖) :
    Bridge.fourPoint ν 0 0 a b ≤ 3*M := by
  have hm : (m : ℝ) ≤ ↑(2*m : ℕ) := Nat.cast_le.mpr (by omega)
  obtain ⟨u, v, hau, huv, hbv, hu, hv⟩ := elbows (hm.trans ha) (hm.trans hb)
  exact combine (Threshold.twoPoint_nonneg hν a) (Threshold.twoPoint_nonneg hν b)
    (Threshold.twoPoint_pos hν u) (Threshold.twoPoint_pos hν v) hM
    ((Threshold.twoPoint_le_axial_of_norm hν ha).trans (hlower v hv))
    ((Threshold.twoPoint_le_axial_of_norm hν hb).trans (hlower u hu))
    (triangle hν a b u) (triangle hν b u v)
    (hcommon a u hau) (hcommon u v huv) (hcommon b v hbv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Radial
end
