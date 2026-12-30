module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Canon
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Forward source bounds in every sufficiently small exponential
tilt around the central time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source

open Finset MeasureTheory Reference Meet.Green
open Meet.Reading (Hilbert)
open Real (exp)
open Chain.Scale.Report.Gain.Carrier
open scoped Classical

variable {ρ γ D B d : ℝ} {o i j n : ℕ}

def gain (D ρ γ : ℝ) := D*(1-ρ*exp γ)⁻¹

theorem gain_nonneg (hD : 0 ≤ D) (hρ : ρ*exp γ < 1) : 0 ≤ gain D ρ γ :=
  mul_nonneg hD (inv_nonneg.mpr (sub_nonneg.mpr hρ.le))

theorem gain_pos (hD : 0 < D) (hρ : ρ*exp γ < 1) : 0 < gain D ρ γ :=
  mul_pos hD (inv_pos.mpr (sub_pos.mpr hρ))

theorem discount_shift (hγ : 0 ≤ γ) (hij : i ≤ j) :
    discount γ (i-o) ≤ discount γ (j-o)*exp γ^(j-i) := by
  rw [discount,discount,← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  have h : (((i:ℤ)-o).natAbs:ℝ) ≤ ((j:ℤ)-o).natAbs+((j-i:ℕ):ℝ) := by
    exact_mod_cast (show ((i:ℤ)-o).natAbs ≤ ((j:ℤ)-o).natAbs+(j-i) by omega)
  linarith only [mul_le_mul_of_nonneg_left h hγ]

theorem accumulate (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (ht : ρ*exp γ < 1)
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hn : n ≤ j+1) :
    ∑ i ∈ range n, D*(B*discount γ (i-o)*ρ^(j-i)) ≤ gain D ρ γ*B*discount γ (j-o) := by
  let H := D*B*discount γ (j-o)
  have hd : 0 < discount γ (j-o) := discount_pos _ _
  have hH : 0 ≤ H := by unfold H; positivity
  have h₁ : ∑ i ∈ range n, D*(B*discount γ (i-o)*ρ^(j-i)) ≤
      ∑ i ∈ range (j+1), H*(ρ*exp γ)^(j-i) := by
    refine (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ =>
      mul_nonneg hD (mul_nonneg (mul_nonneg hB (discount_pos _ _).le) (pow_nonneg hρ _)))).trans ?_
    refine sum_le_sum fun i hi => ?_
    have he := discount_shift (o := o) hγ (Nat.le_of_lt_succ (mem_range.mp hi))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he hB) (pow_nonneg hρ _)) hD).trans_eq ?_
    unfold H
    rw [mul_pow]
    ring
  have hs := summable_geometric_of_lt_one (mul_nonneg hρ (Real.exp_pos γ).le) ht
  refine h₁.trans ?_
  rw [← sum_range_reflect (fun i => H*(ρ*exp γ)^(j-i)) (j+1)]
  have he (i) (hi : i ∈ range (j+1)) : j-(j+1-1-i) = i := by have := mem_range.mp hi; omega
  rw [sum_congr rfl (fun i hi => congrArg (fun l => H*(ρ*exp γ)^l) (he i hi)),← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun _ _ => by positivity) hH).trans_eq ?_
  rw [tsum_geometric_of_lt_one (mul_nonneg hρ (Real.exp_pos γ).le) ht]
  unfold H gain
  ring

variable {E : Type*} [NormedAddCommGroup E] {b : ℕ → ℕ → E}

theorem force_bound (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (ht : ρ*exp γ < 1)
    (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hb : ∀ i ≤ j, ‖b i j‖ ≤ D*(B*discount γ (i-o)*ρ^(j-i))) :
    ‖force b j‖ ≤ gain D ρ γ*B*discount γ (j-o) :=
  (norm_sum_le _ _).trans ((sum_le_sum fun i hi => hb i (Nat.le_of_lt_succ (mem_range.mp hi))).trans
    (accumulate hγ hρ ht hD hB le_rfl))

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ → Letters A} {k : ℕ} {W : ∀ _ j : ℕ, Hilbert (q j)}

theorem direct_bound (hk : 1 ≤ k) (hd : 0 < d) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (ht : ρ*exp γ < 1)
    (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hW : ∀ i ≤ j, Bound (q j) k d (D*(B*discount γ (i-o)*ρ^(j-i))) (W i j)) :
    Bound (q j) k d (gain D ρ γ*B*discount γ (j-o)) (direct W j) :=
  (Bound.sum hk hd (S := range (j+1)) (fun i hi => hW i (Nat.le_of_lt_succ
    (mem_range.mp hi)))).mono le_rfl le_rfl (accumulate hγ hρ ht hD hB le_rfl)

variable {I : Type} [Fintype I] {p : Letters A}

theorem column_bound (hk : 1 ≤ k) (hd : 0 < d)
    {L : (I → ℝ) →ₗ[ℝ] Hilbert p} (hL : ∀ x, Bound p k d D (L (Pi.single x 1)))
    (u : I → ℝ) : Bound p k d (Fintype.card I*(D*‖u‖)) (L u) := by
  have he : u = ∑ i, u i • Pi.single i (1:ℝ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [he,map_sum]
  simp only [map_smul]
  refine (Bound.sum hk hd (S := univ) (fun i _ => (hL i).scale (u i))).mono le_rfl le_rfl ?_
  refine (sum_le_card_nsmul univ _ (D*‖u‖) fun i _ => ?_).trans_eq ?_
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (hL i).nonneg
  · rw [card_univ,nsmul_eq_mul]

theorem response_bound (hk : 1 ≤ k) (hd : 0 < d) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (ht : ρ*exp γ < 1)
    (hD : 0 ≤ D) (hB : 0 ≤ B) {L : ∀ _ j : ℕ, (I → ℝ) →ₗ[ℝ] Hilbert (q j)} {u : ℕ → I → ℝ}
    (hL : ∀ i < j, ∀ x, Bound (q j) k d (D*ρ^(j-i)) (L i j (Pi.single x 1)))
    (hu : ∀ i < j, ‖u i‖ ≤ B*discount γ (i-o)) :
    Bound (q j) k d (gain (Fintype.card I*D) ρ γ*B*discount γ (j-o)) (response L u j) := by
  have h₁ (i) (hi : i ∈ range j) :
      Bound (q j) k d (Fintype.card I*D*(B*discount γ (i-o)*ρ^(j-i))) (L i j (u i)) := by
    refine (column_bound hk hd (hL i (mem_range.mp hi)) (u i)).mono le_rfl le_rfl ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hu i (mem_range.mp hi)) (by positivity : 0 ≤ D*ρ^(j-i))) (Nat.cast_nonneg _)).trans_eq ?_
    ring
  exact (Bound.sum hk hd h₁).mono le_rfl le_rfl
    (accumulate hγ hρ ht (by positivity) hB (Nat.le_succ j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source
end
