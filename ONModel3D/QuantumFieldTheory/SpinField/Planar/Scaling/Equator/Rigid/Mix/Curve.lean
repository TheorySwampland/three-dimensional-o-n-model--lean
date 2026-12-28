module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mix.Weight
import Mathlib.Tactic.Ring

/-! Assemble four analytic paths with the scalar coefficients. Their
bottom traces remain in the same closed real subspace. Only the first
path's derivative survives at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix

open Complex Filter Set Metric UniqueCFT.Modular.Borchers
open scoped Real InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : ClosedSubmodule ℝ H} {X : Fin 4 → ℂ → H} {V : Fin 4 → H}

def combine (w : Fin 4 → ℂ) (x : Fin 4 → H) := ∑ i, w i • x i

namespace Param
variable (a : Param)

def curve (X : Fin 4 → ℂ → H) (z : ℂ) := combine (a.scalar (disk z)) (fun i => X i z)

def speed (X : Fin 4 → ℂ → H) (V : Fin 4 → H) :=
  V 0 + combine a.slope (fun i => X i 0)

theorem center (X : Fin 4 → ℂ → H) : a.curve X 0 = X 0 0 := by
  simp [curve, combine, disk_zero, a.scalar_zero, Fin.sum_univ_succ]

theorem mem (hx : ∀ i, ∀ t : ℝ, X i t ∈ A) (t : ℝ) : a.curve X t ∈ A := by
  rw [curve, disk_base, combine]
  apply A.sum_mem
  intro i _
  obtain ⟨r, hr⟩ := a.scalar_real (base t) i
  rw [hr, Complex.coe_smul]
  exact A.smul_mem _ (hx i t)

theorem coefficient_bound (i : Fin 4) : Half.Bounded (fun z => a.scalar (disk z) i) := by
  have hv (z : ℂ) (hz : z ∈ strip) : |z.im| ≤ π := (abs_of_nonneg hz.1).trans_le hz.2
  have hd (z : ℂ) (hz : z ∈ strip) : DifferentiableAt ℂ (fun z => a.scalar (disk z) i) z :=
    (a.diff i _).comp z (disk_diff (hv z hz))
  obtain ⟨B, hp, hb⟩ := ((isCompact_closedBall (0 : ℂ) 1).image
    (a.diff i).continuous).isBounded.exists_pos_norm_lt
  exact ⟨fun z hz => (hd z (punctured_le (interior_le hz))).differentiableWithinAt,
    fun z hz => (hd z hz).continuousAt.continuousWithinAt, B, hp,
    fun z hz => (hb _ (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (disk_norm (hv z hz))))).le⟩

theorem bounded (hx : ∀ i, Half.Bounded (X i)) : Half.Bounded (a.curve X) := by
  choose B _hB hb using fun i => (a.coefficient_bound i).bound
  choose C _hc hd using fun i => (hx i).bound
  unfold curve combine
  refine Half.Bounded.of_bound (B := ∑ i, B i * C i) ?_ ?_ ?_
  · exact DifferentiableOn.fun_sum (u := Finset.univ) fun i _ => (a.coefficient_bound i).diff.smul (hx i).diff
  · exact continuousOn_finsetSum Finset.univ fun i _ =>
      (a.coefficient_bound i).continuous.smul (hx i).continuous
  intro z hz
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul (hb i z hz) (hd i z hz) (norm_nonneg _) ((norm_nonneg _).trans (hb i z hz))

theorem hasDerivAt (hv : ∀ i, HasDerivAt (fun t : ℝ => X i t) (V i) 0) :
    HasDerivAt (fun t : ℝ => a.curve X t) (a.speed X V) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (a.derivative i).smul (hv i)
  simp only [ofReal_zero, disk_zero, a.scalar_zero, Finset.sum_add_distrib] at h
  refine h.congr_deriv ?_
  rw [speed, combine]
  congr 1
  simp [Fin.sum_univ_succ]

theorem imag (X : Fin 4 → ℂ → H) (V : Fin 4 → H) :
    (⟪a.curve X 0, a.speed X V⟫_ℂ).im =
      (⟪X 0 0, V 0⟫_ℂ).im +
        (a.t * a.v.coeff 1 * (⟪X 0 0, X 3 0⟫_ℂ).im -
          a.q.coeff 1 * (⟪X 0 0, X 1 0⟫_ℂ).im) / 4 := by
  simp [center, speed, combine, slope, Fin.sum_univ_succ, inner_smul_right,
    sq, div_eq_mul_inv]
  ring

end Param
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix
end
