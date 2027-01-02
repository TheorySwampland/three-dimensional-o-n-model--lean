module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A strict interval of exponential weights for the full transposed sequence, including every entry of the vacuum row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Network
open Flow.Channel (rest coefficient)
open scoped Classical InnerProductSpace Topology _root_.Ring

variable {H κ : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype κ] {t : H →L[ℝ] H}
    {f : (κ → ℝ) →L[ℝ] H} {g : H →L[ℝ] κ → ℝ} {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    {e : (Fin 1 → ℝ) →L[ℝ] H} {q : ℝ}
    {N : (κ → ℝ) →L[ℝ] Fin 1 → ℝ} {k : ℕ}

local notation "W₀" => (κ ⊕ Fin 1) → ℝ
local notation "K₀" => κ → ℝ
local notation "E₀" => Fin 1 → ℝ
local notation "R₀" => rest t f g D

set_option maxHeartbeats 1300000 in
theorem sequence_decay (N : (K₀) →L[ℝ] E₀) (P : ℕ → (K₀) →L[ℝ] K₀)
    (B : ℕ → (E₀) →L[ℝ] K₀) {C M : ℝ} (hq : 0 ≤ q) (hl : q < 1)
    (hp : ∀ j, ‖P j‖ ≤ C*q^j) (hb : ∀ j, ‖B j‖ ≤ M*q^j) (k : ℕ) :
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1,
      Summable (fun j => ‖sequence N P B j‖ * (weight ρ (shift k j))⁻¹) := by
  obtain ⟨b,hq',hb'⟩ := exists_between hl
  obtain ⟨ρ,⟨hρ,_,hk⟩,hρ'⟩ := ((weight_interval k hb').and self_mem_nhdsWithin).exists
  have hr := hq'.trans_le hk
  have hs := summable_geometric_of_lt_one
    (div_nonneg hq (pow_pos hρ k).le)
    ((div_lt_one (pow_pos hρ _)).mpr hr)
  let A := ‖(crown (κ := κ))‖ * (M*q) + ‖(bridge (κ := κ))‖ * C
  refine ⟨ρ,⟨hρ,hρ'⟩,(summable_nat_add_iff 1).mp ?_⟩
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (norm_nonneg _)
    (inv_nonneg.mpr (weight_pos hρ _).le)) (fun j => ?_)
    (hs.mul_left (A * (ρ^k)⁻¹))
  have he : ‖sequence N P B (j+1)‖ ≤ A*q^j := by
    refine (norm_sub_le ..).trans ((add_le_add
      ((crown.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)))
      ((bridge.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hp _) (norm_nonneg _)))).trans_eq ?_)
    rw [pow_succ]
    unfold A
    ring
  refine (mul_le_mul_of_nonneg_right he (inv_nonneg.mpr (weight_pos hρ _).le)).trans_eq ?_
  rw [weight,shift,Int.natAbs_natCast,pow_mul,← inv_pow,pow_succ,div_eq_mul_inv,mul_pow]
  ring

def vacuumStep (t : H →L[ℝ] H) (f : (K₀) →L[ℝ] H) (g : H →L[ℝ] K₀)
    (D : (K₀) →L[ℝ] K₀) (e : (E₀) →L[ℝ] H) (j : ℕ) :=
  g.comp ((rest t f g D^j).comp e)

theorem vacuum_step_bound (h : Flow.Channel t f g D e q) (j : ℕ) :
    ‖vacuumStep t f g D e j‖ ≤ ‖g‖ * ‖(1 : H →L[ℝ] H)‖ * ‖e‖ * q^j := by
  refine (g.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left
    (((R₀^j).opNorm_comp_le e).trans
      (mul_le_mul_of_nonneg_right (h.power_bound _) (norm_nonneg _))) (norm_nonneg _)).trans_eq ?_)
  ring

theorem decay (h : Flow.Channel t f g D e q) (N : (K₀) →L[ℝ] E₀) (k : ℕ) :
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, Summable (fun j =>
      ‖sequence N (coefficient t f g D) (vacuumStep t f g D e) j‖ *
        (weight ρ (shift k j))⁻¹) :=
  sequence_decay N _ _ h.nonneg h.small h.coefficient_bound (vacuum_step_bound h) k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
