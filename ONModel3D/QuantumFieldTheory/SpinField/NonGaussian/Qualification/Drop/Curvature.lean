module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log
public import MaximalCorrelation.Curvature
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pointwise curvature at a positive gap. Apply a reflected pairing to
two spins, leaving at least b steps for each self-pairing. The estimate
is relative to the axial correlation at b, even when the ordinary
box average is much larger. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open MeasureTheory Threshold
open Critical (spinSignal spinSignal_local)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {x : Site} {r b t : ℕ}

theorem magnetic_order (hν : IsFreeBoundaryState betaChi ν) :
    Charge.HasMirrorOrder (twoPoint ν) := by
  rw [← show Charge.harmonic ν 1 = twoPoint ν from funext (Charge.harmonic_one ν)]
  exact Charge.harmonic_mirrorOrder betaChi_pos.le hν (.inl rfl)

/-- Second difference with an arbitrary span along an axial or diagonal
normal. The lag b and the span t can be chosen independently. -/
theorem axial_curvature (hν : IsFreeBoundaryState betaChi ν) (hrb : r ≤ b)
    (n : Normal) (hx : 4 * (b : ℤ) ≤ n.ht x) (t : ℕ) :
    |twoPoint ν x - 2 * twoPoint ν (x + (t : ℤ) • n.v) +
      twoPoint ν (x + ((2*t : ℕ) : ℤ) • n.v)| ≤
      (t : ℝ)^2 / ((b : ℝ) + 1)^2 * axial ν r := by
  obtain ⟨hr, hs, _⟩ := reflected hν
  let k := 3 * (b : ℤ)
  let y := (2 * (b : ℤ)) • n.v
  have hy : n.ht y = 4 * (b : ℤ) := by unfold y; rw [n.ht_zsmul_v]; ring
  have hu (w : Site) (hw : 4 * (b : ℤ) ≤ n.ht w) : {w} ⊆ {z | k ≤ n.ht z} :=
    Set.singleton_subset_iff.mpr (show k ≤ n.ht w by unfold k; omega)
  have h := n.pair_second_diff_span_le hr (Set.finite_singleton x) (hu x hx)
    (Set.finite_singleton y) (hu y hy.ge) (spinSignal_local ν 0 x) (spinSignal_local ν 0 y) b t
  have he (j : ℕ) : n.mirror (k - ↑(b+j)) y = -(j : ℤ) • n.v := by
    rw [Normal.mirror, hy]
    unfold y k
    rw [← add_smul, show 2 * (b : ℤ) + (3*b - ↑(b+j) - 4*b) = -j by omega]
  have he₀ : n.mirror (k - ↑b) y = 0 := by simpa using he 0
  simp only [hs.pair_signal hr.stationary, he₀, he, Nat.cast_zero, sub_zero, neg_smul,
    sub_neg_eq_add, ← twoPoint_eq] at h
  have hb (w : Site) (hw : 4 * (b : ℤ) ≤ n.ht w) :
      twoPoint ν (w - n.mirror k w) ≤ axial ν r := by
    apply (magnetic_order hν).le_axis
    rw [← dist_zero_right, dist_sub_eq_dist_add_left, zero_add, n.dist_mirror, abs_sub_comm]
    exact le_trans (by exact_mod_cast (show (r : ℤ) ≤ n.ht w - k by unfold k; omega))
      (le_abs_self _)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (Real.sqrt_le_sqrt (mul_le_mul (hb x hx) (hb y hy.ge)
    (twoPoint_nonneg hν _) (axial_nonneg hν _))).trans_eq
    (Real.sqrt_mul_self (axial_nonneg hν _))

theorem centered_curvature (hν : IsFreeBoundaryState betaChi ν) (hrb : r ≤ b)
    (n : Normal) (hx : 4 * (b : ℤ) + 2 * t ≤ n.ht x) :
    |twoPoint ν (x - (t : ℤ) • n.v) - 2 * twoPoint ν x +
      twoPoint ν (x + (t : ℤ) • n.v)| ≤
      (t : ℝ)^2 / ((b : ℝ) + 1)^2 * axial ν r := by
  have he : 4 * (b : ℤ) ≤ n.ht (x - (t : ℤ) • n.v) := by
    rw [map_sub, n.ht_zsmul_v]
    omega
  have h := axial_curvature hν hrb n he t
  rw [sub_add_cancel, show x - (t : ℤ) • n.v + ((2*t : ℕ) : ℤ) • n.v =
      x + (t : ℤ) • n.v by
    rw [Nat.cast_mul, Nat.cast_two, two_mul, add_smul]
    abel] at h
  exact h

/-- Evenness at a coordinate plane. -/
theorem transverse_even (hν : IsFreeBoundaryState betaChi ν) {j : Fin 3}
    (hx : x j = 0) (d : ℤ) :
    twoPoint ν (x - Pi.single j d) = twoPoint ν (x + Pi.single j d) := by
  have he : axisReflection j 0 (x + Pi.single j d) = x - Pi.single j d := by
    ext l
    by_cases hl : l = j <;> simp [axisReflection, hl, hx]
  rw [← he, (magnetic_order hν).reflect_zero]

/-- Subtract the diagonal second difference from the longitudinal one.
Since the transverse coordinate of the central site vanishes, reflection
turns the result into twice the desired tangential difference. -/
theorem transverse_curvature (hν : IsFreeBoundaryState betaChi ν) (hrb : r ≤ b)
    {i j : Fin 3} (hij : i ≠ j) (hj : x j = 0)
    (hi : 4 * (b : ℤ) + 2 * t ≤ x i) :
    |twoPoint ν x - twoPoint ν (x + Pi.single j (t : ℤ))| ≤
      (t : ℝ)^2 / ((b : ℝ) + 1)^2 * axial ν r := by
  have hd := centered_curvature (t := t) (x := x) hν hrb
    (Normal.diag i j hij 1 (.inl rfl)) (by simpa [hj] using hi)
  have ha := centered_curvature (t := t) (x := x + Pi.single j (t : ℤ)) hν hrb
    (Normal.axis i) (by simp only [Normal.axis_ht, Pi.add_apply, Pi.single_eq_of_ne hij]; omega)
  have hs (k : Fin 3) : (t : ℤ) • (Pi.single k 1 : Site) = Pi.single k (t : ℤ) := by
    rw [← Pi.single_smul]
    simp
  let u : Site := Pi.single i (t : ℤ)
  let w : Site := Pi.single j (t : ℤ)
  rw [Normal.diag_v, smul_add, hs, hs, ← sub_sub,
    transverse_even hν (x := x - u) (j := j) (by simp [u, hj, hij.symm])] at hd
  rw [Normal.axis_v, hs, show x + w - u = x - u + w by abel,
    show x + w + u = x + (u + w) by abel] at ha
  apply abs_le.mpr
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  unfold u w at *
  constructor <;> linarith only [hd₁, hd₂, ha₁, ha₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification
