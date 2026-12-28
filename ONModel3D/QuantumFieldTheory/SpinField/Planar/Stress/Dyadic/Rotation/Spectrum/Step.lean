module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Read

/-! # Integer time evolution and the vacuum vector -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : Grid.Law} {t : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]


def along (t : Fin 3) (m : ℤ) : Site := Pi.single t m

def across (t : Fin 3) (v : Site) : Site := Function.update v t 0

@[simp] theorem along_time (t : Fin 3) (m : ℤ) : along t m t = m := by simp [along]

@[simp] theorem across_time (t : Fin 3) (v : Site) : across t v t = 0 := by simp [across]

theorem split_site (t : Fin 3) (v : Site) :
    along t (v t) + across t v = v := by
  ext j
  by_cases h : j = t <;> simp [along, across, h]

theorem along_add (t : Fin 3) (m n : ℤ) :
    along t (m+n) = along t m + along t n := by
  ext j
  by_cases h : j = t <;> simp [along, h]

theorem across_add (t : Fin 3) (v w : Site) :
    across t (v+w) = across t v + across t w := by
  ext j
  by_cases h : j = t <;> simp [across, h]

theorem across_along (t : Fin 3) (m : ℤ) : across t (along t m) = 0 := by
  ext j
  by_cases h : j = t <;> simp [along, across, h]

namespace Layer

variable (L : Layer ν t H)

theorem T_star : star L.T = L.T := L.T_positive.isSelfAdjoint

theorem U_unitary (v : Site) : L.U v ∈ unitary (H →L[ℂ] H) := by
  exact ⟨by rw [L.U_star, ← L.U_add, neg_add_cancel, L.U_zero],
    by rw [L.U_star, ← L.U_add, add_neg_cancel, L.U_zero]⟩

theorem U_norm (v : Site) : ‖L.U v‖ ≤ 1 := by
  refine (L.U v).opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp, (L.U_unitary v).1,
    one_apply_eq_self, inner_self_eq_norm_sq]

theorem U_along (m : ℤ) : L.U (along t m) = 1 := by
  rw [← show L.U (across t (along t m)) = L.U (along t m) from L.U_update _,
    across_along, L.U_zero]

theorem T_shift (n : ℕ) (w : HalfWord t) :
    (L.T^n) (L.V w) = L.V (w.shift (along t n) (by simp)) := by
  have h := L.shift (along t n) (by simp) w
  simpa only [L.U_along, along_time, Int.toNat_natCast, mul_one] using h

theorem T_vac : L.T L.vac = L.vac := by
  have h := L.T_shift 1 (HalfWord.empty t)
  rw [pow_one, HalfWord.shift_empty] at h
  exact h

theorem U_vac (v : Site) : L.U v L.vac = L.vac := by
  have h := L.shift (across t v) (by simp) (HalfWord.empty t)
  simpa only [HalfWord.shift_empty, across_time, Int.toNat_zero, pow_zero, one_mul,
    show L.U (across t v) = L.U v from L.U_update _] using! h

theorem vac_norm : ‖L.vac‖ = 1 := by
  have he : ⟪L.vac, L.vac⟫_ℂ = 1 := by
    rw [vac, L.pair, kernel]
    simp
  have hi := inner_self_eq_norm_sq (𝕜 := ℂ) L.vac
  rw [he] at hi
  change (1 : ℝ) = ‖L.vac‖ ^ 2 at hi
  nlinarith [norm_nonneg L.vac]

theorem step_apply (v : Site) (hv : 0 ≤ v t) (w : HalfWord t) :
    L.step v (L.V w) = L.V (w.shift v hv) := L.shift v hv w

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum
end
