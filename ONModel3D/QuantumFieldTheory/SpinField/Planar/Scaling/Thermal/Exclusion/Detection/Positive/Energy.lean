module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Pairing

/-! Along a single charged radial expansion every mode has at least
the charge energy. The norm estimate is uniform over the entire
spectrum, without a truncation parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed (prediction IsBoundedObservable)
open Stress.Fixed.Shell (mirror mirror_nonneg Transfers)
open NonGaussian (betaChi)
open Wall (Observable)
open Mixing (factor distance factor_pos cast_distance distance_le)
open scoped Topology

open Selection.Threshold
open Mixing (Component multiplier multiplier_pos multiplier_mono)
open scoped InnerProductSpace

variable {P : Fiber} {χ : P.Charge}

private theorem partial_bound (x : Component P χ) (S : Finset ℝ) (k : ℕ) :
    ‖∑ e ∈ S, multiplier k e • x.mode e‖ ≤
      multiplier k (P.bottom χ) * ‖∑ e ∈ S, x.mode e‖ := by
  have squares (v : ℝ → P.E) (hv : ∀ e, v e ∈ level P.heat e) :
      ‖∑ e ∈ S, v e‖ ^ 2 = ∑ e ∈ S, ‖v e‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [inner_sum,Finset.sum_eq_single_of_mem e he,real_inner_self_eq_norm_sq]
    exact fun f _ hf => Mixing.distinct (hv e) (hv f) hf.symm
  refine le_of_sq_le_sq ?_ (mul_nonneg (multiplier_pos ..).le (norm_nonneg _))
  rw [squares _ (fun e => (level P.heat e).smul_mem _ (x.eigen e)),mul_pow,
    squares _ x.eigen,Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases h : x.mode e = 0
  · simp [h]
  have he : P.bottom χ ≤ e := P.bottom_le (χ := χ) (x.eigen e) (by rwa [x.own])
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (multiplier_pos ..),mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (multiplier_pos k e).le (multiplier_mono k he) _) (sq_nonneg _)

theorem norm_step (x : Component P χ) (k : ℕ) :
    ‖x.state k‖ ≤ multiplier k (P.bottom χ) * ‖x.state 0‖ := by
  have h : Tendsto (fun S : Finset ℝ => ∑ e ∈ S, multiplier k e • x.mode e)
      atTop (𝓝 (x.state k)) := x.expansion k
  have h₀ : Tendsto (fun S : Finset ℝ => ∑ e ∈ S, x.mode e) atTop (𝓝 (x.state 0)) :=
    x.initial
  exact le_of_tendsto_of_tendsto' h.norm (h₀.norm.const_mul _) (fun S => partial_bound x S k)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {a M : ℝ} {X : ι → Observable}

/-- The reflected two-point limits of the raw lattice array. The
operators taking radial states to the physical plane are contractions. -/
def Expansion (P : Fiber) (χ : P.Charge) (l : Filter ι) (N : ι → ℕ)
    (X : ι → Observable) (a M : ℝ) : Prop :=
  ∃ x : Component P χ, ‖x.state 0‖ ≤ M ∧ ∀ k : ℕ,
    ∃ T : P.E →L[ℝ] P.E, ‖T‖ ≤ 1 ∧
      Tendsto (fun i => Mixing.reflection (X i) (X i) (distance (radius a (N i)) k))
        l (𝓝 (‖T (x.state k)‖^2))

theorem Expansion.decay (h : Expansion P χ l N X a M) (k : ℕ) :
    ∀ᶠ i in l, (factor k)^(P.bottom χ) *
      mirror (XY.freeState betaChi) (X i) (distance (radius a (N i)) k) ≤
      2^(P.bottom χ) * M + 1 := by
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨T,hT,hlim⟩ := h k
  have h₁ := hlim.sqrt
  rw [Real.sqrt_sq (norm_nonneg _)] at h₁
  have ht : ‖T (x.state k)‖ ≤ multiplier k (P.bottom χ) * M := by
    refine (T.le_of_opNorm_le hT _).trans ?_
    rw [one_mul]
    exact (norm_step x k).trans (mul_le_mul_of_nonneg_left hx (multiplier_pos ..).le)
  have h₂ : (factor k)^(P.bottom χ) * ‖T (x.state k)‖ ≤ 2^(P.bottom χ) * M := by
    refine (mul_le_mul_of_nonneg_left ht (Real.rpow_pos_of_pos (factor_pos k) _).le).trans_eq ?_
    rw [factor,multiplier,Real.mul_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity)]
    field_simp
  exact (h₁.const_mul ((factor k)^(P.bottom χ))).eventually_le_const
    (lt_add_of_le_of_pos h₂ zero_lt_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
