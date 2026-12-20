module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.HarmonicLine
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Inclination
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Expansion

/-! Pair the quartic identity only with the longitudinal wave. At the interior
critical point the quartic is nonzero. Then a second inclination forces the
axial quadratic reading to vanish, continuity/small.md, lines 53–58. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Radial

open Longitudinal PolynomialField

variable {N : ℕ+} {β k c d : ℝ} {x y z : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)} {T : Spin N → ℝ}
    {E : (Spin N → ℝ) →ₗ[ℝ] ℝ}

theorem square_zero (hν : Face.IsMaximal β x ν) (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hw : HasWave (encode N) ν W) (hxy : x ≠ y)
    (hk : 0 < k) (hkn : k < N.val)
    (hM : ∀ E, Invariant x E → Moments E (axisValue x) (axisValue y) T N.val k)
    (hT : DegreeLE 2 T) (ht : RotationDerivative (axisGenerator x y) T 0)
    (ha : ∀ c d : ℝ, c^2 + d^2 = 1 → 0 ≤ c → 0 ≤ d →
      Associated ν.toMeasure (tilted (axisValue x) (axisValue y) T c d) ∧
        ∀ s, tilted (axisValue x) (axisValue y) T c d s ∈ Set.Icc 0 1) :
    longitudinal W x (axisValue x ^ 2) = 0 := by
  have hnum : 1 < (N.val : ℝ) := by exact_mod_cast (show 1 < N.val from hN)
  obtain ⟨E,hE⟩ := exists_axisMean_extension ν
  let ℓ := longitudinal W x
  let X := axisValue x
  let Y := axisValue y
  have hL := hM ℓ (invariant_longitudinal hw hν hβ)
  refine longitudinal_square_zero (b := a₄ ℓ X Y) hnum hk hkn
    (a₂_pos hν hβ hm hxy hE) (a₄_pos hν hβ hm hxy hE) ?_
  intro u hu
  let c := Real.sqrt u
  let d := Real.sqrt (1-u)
  have hc : 0 < c := Real.sqrt_pos.mpr hu.1
  have hd : 0 < d := Real.sqrt_pos.mpr (sub_pos.mpr hu.2)
  have hc' : c^2 = u := Real.sq_sqrt hu.1.le
  have hcd : c^2 + d^2 = 1 := by
    rw [hc', show d^2 = 1-u from Real.sq_sqrt (sub_nonneg.mpr hu.2.le), add_sub_cancel]
  obtain ⟨h,hb⟩ := ha c d hcd hc.le hd.le
  have hv := harmonic_wave hν hN hβ hm hw hxy hE (hM E (invariant_mean hν hβ hE))
    hT ht hcd hc hd h hb
  dsimp only at hv
  rw [← hc', ← hL.polynomial_eval hnum hcd, ← hL.tilted_eval hnum hcd (longitudinal_one hw x)]
  simp only [ℓ, longitudinal_apply, hv, real_inner_smul_left]

theorem Split.pairing_one (D : Split {x} x y) (hν : Face.IsMaximal β x ν)
    (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (hw : HasWave (encode N) ν W) (hxy : x ≠ y) :
    longitudinal W x (fun s => proj {x} s s) = 0 := by
  have he : (fun s => proj {x} s s) = axisValue x ^ 2 :=
    funext fun s => by rw [proj_singleton, Pi.pow_apply, sq]; rfl
  rw [he]
  exact square_zero (k := 1) (T := 0) hν hN hβ hm hw hxy zero_lt_one
    (by exact_mod_cast (show 1 < N.val from hN)) (fun _ h => h.moments_one hxy)
    (DegreeLE.const 0) (RotationDerivative.const _ 0)
    (fun _ _ => D.tilt_one hν hβ hxy)

theorem Split.pairing_two (D : Split {x,z} x y) (hν : Face.IsMaximal β x ν)
    (hN : 3 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (hw : HasWave (encode N) ν W) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    longitudinal W x (fun s => proj {x,z} s s) = 0 := by
  have he : (fun s => proj {x,z} s s) = axisValue x ^ 2 + axisValue z ^ 2 := by
    funext s
    rw [proj_pair hxz, Pi.add_apply, Pi.pow_apply, Pi.pow_apply, sq, sq]
    rfl
  have hz := square_zero (k := 2) (T := axisValue z ^ 2) hν (by omega) hβ hm hw hxy
    zero_lt_two (by exact_mod_cast (show 2 < N.val from hN)) (fun _ h => h.moments_two hxy hxz hyz)
    ((degree_axisValue z).pow 2) (rotation_extra hxz hyz)
    (fun _ _ => D.tilt_two hν hβ hxy hxz hyz)
  have hs := ((invariant_longitudinal hw hν hβ).moments_two hxy hxz hyz).square
  have hz' := (invariant_longitudinal hw hν hβ).side_square hxy hxz
  rw [he, map_add, hz, zero_add, hz']
  rw [hz, zero_add, longitudinal_one hw] at hs
  have hn : 1 < (N.val : ℝ) := by exact_mod_cast (show 1 < N.val by omega)
  exact (mul_eq_zero.mp hs).resolve_left (sub_pos.mpr hn).ne'

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
