module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Low

/-! # The principal momentum phases on integral displacements -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate


namespace Joint

variable {ν : Grid.Law} {t : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] {L : Layer ν t H}
    {R : ℝ} {j k : Fin 3}

variable (J : Joint L K)

theorem phase_multiple (j : Fin 3) (m : ℤ) (z : K) (p : ℝ)
    (hp : Complex.exp (p * Complex.I) = J.chi (along j 1) z) :
    J.chi (along j m) z = Complex.exp (m * (p * Complex.I)) := by
  have hm (n : ℕ) : J.chi (along j n) z = Complex.exp (n * (p * Complex.I)) := by
    induction n with
    | zero =>
      have he : along j 0 = 0 := by simp [along]
      rw [Nat.cast_zero, Nat.cast_zero, he, J.chi_zero, zero_mul, Complex.exp_zero]
    | succ n ih =>
      rw [Nat.cast_succ, along_add, J.chi_add, ih, Nat.cast_succ, add_mul,
        one_mul, Complex.exp_add, hp]
  cases m with
  | ofNat n => simpa using hm n
  | negSucc n =>
    have he : along j (Int.negSucc n) = -along j ((n+1:ℕ) : ℤ) := by
      ext i
      by_cases h : i = j <;> simp [along, h]; omega
    rw [he, J.chi_neg, hm, ← Complex.exp_conj]
    congr 1
    simp
    ring

theorem decompose (htj : t ≠ j) (htk : t ≠ k) (hjk : j ≠ k) (v : Site) :
    across t v = along j (v j) + along k (v k) := by
  ext i
  have he : i = t ∨ i = j ∨ i = k := by omega
  rcases he with rfl | rfl | rfl <;>
    simp [across, along, htj, htk, hjk, Ne.symm htj, Ne.symm htk, Ne.symm hjk]

theorem transverse_phase (htj : t ≠ j) (htk : t ≠ k) (hjk : j ≠ k)
    (hR : 1 ≤ R) (hj : J.Axial j) (hk : J.Axial k)
    (v : Site) (z : J.band R) :
    J.chi v z = Complex.exp ((v j : ℂ) * (J.momentum hR hj z * Complex.I)) *
      Complex.exp ((v k : ℂ) * (J.momentum hR hk z * Complex.I)) := by
  rw [← show J.chi (across t v) z = J.chi v z from J.chi_update v z]
  rw [decompose htj htk hjk, J.chi_add,
    J.phase_multiple _ _ _ _ (J.momentum_exp hR hj z),
    J.phase_multiple _ _ _ _ (J.momentum_exp hR hk z)]

theorem power_exp (z : J.band R) (n : ℕ) :
    Complex.exp (-((n : ℂ) * J.energy R z)) = (J.level z : ℂ)^n := by
  rw [← mul_neg, Complex.exp_natCast_mul, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, J.exp_energy]

theorem physical_symbol (htj : t ≠ j) (htk : t ≠ k) (hjk : j ≠ k)
    (hR : 1 ≤ R) (hj : J.Axial j) (hk : J.Axial k)
    (v : Site) (hv : 0 ≤ v t) (z : J.band R) :
    (J.modes hR hj hk).symbol 0 ((v t : ℂ) / R) ((v j : ℂ) / R)
      ((v k : ℂ) / R) z = (J.level z : ℂ) ^ (v t).toNat * J.chi v z := by
  rw [J.transverse_phase htj htk hjk hR hj hk, ← J.power_exp z,
    ← Complex.exp_add, ← Complex.exp_add]
  simp only [modes, Cone.Modes.symbol, ContinuousMap.coe_mk, Cone.multiplier,
    Cone.time, Cone.space, Complex.cos_zero, Complex.sin_zero, mul_zero, mul_one,
    add_zero, sub_zero]
  congr 1
  have hm : ((v t).toNat : ℂ) = (v t : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hv
  have hr : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rw [hm]
  field_simp

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum
end
