module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Trim
import Mathlib.Tactic.Positivity

/-! Vacuum estimates suffice for the local limit when each squared
error commutes after compression with a fixed cyclic algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Filter ContinuousLinearMap Loop.Time.Light.Recover
open scoped InnerProductSpace Topology

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {V : H →ₗᵢ[ℂ] E} {M : VonNeumannAlgebra H} {Y X T : E →L[ℂ] E}

variable {Ω : H} {A : VonNeumannAlgebra H}

private theorem cyclic_limit (hcyc : Dense {y : H | ∃ S : H →L[ℂ] H, S ∈ A ∧ y = S Ω})
    {Z : ℕ → E →L[ℂ] E} {C : ℝ} (hb : ∀ n, ‖Z n‖ ≤ C)
    (hc : ∀ n, pullback V (star (Z n - T) * (Z n - T)) ∈ A.commutant)
    (hv : ∀ n, ‖Z n (V Ω) - T (V Ω)‖ ≤ 1 / ((n:ℝ)+1)) :
    ∀ x : H, Tendsto (fun n => Z n (V x)) atTop (𝓝 (T (V x))) := by
  have hz : Tendsto (fun n => (Z n - T) (V Ω)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) hv tendsto_one_div_add_atTop_nhds_zero_nat)
  have h := tendsto_of_cyclic (Z := fun n => Z n - T) (C := C + ‖T‖) hcyc
    (fun n => (norm_sub_le _ _).trans (add_le_add (hb n) le_rfl)) hc hz
  exact fun x => tendsto_sub_nhds_zero_iff.mp (h x)

theorem Local.of_vacuum {C : ℝ}
    (hcyc : Dense {y : H | ∃ S : H →L[ℂ] H, S ∈ A ∧ y = S Ω})
    (h : ∀ ε : ℝ, 0 < ε → ∃ T : E →L[ℂ] E, ‖T‖ ≤ C ∧ Local V M Y T ∧
      pullback V ((T - X) * star (T - X)) ∈ A.commutant ∧
      ‖star T (V Ω) - star X (V Ω)‖ ≤ ε) : Local V M Y X := by
  choose B hb hl hc hv using fun n : ℕ => h (1 / ((n:ℝ)+1)) (by positivity)
  apply Local.of_adjoint (l := atTop) hl
  refine cyclic_limit (Z := fun n => star (B n)) hcyc
    (fun n => (norm_star _).trans_le (hb n)) ?_ hv
  intro n
  simpa only [star_sub,star_star] using hc n

theorem Local.of_vacuum_cut
    (hcyc : Dense {y : H | ∃ S : H →L[ℂ] H, S ∈ A ∧ y = S Ω})
    (h : ∀ ε : ℝ, 0 < ε → ∃ P : E →L[ℂ] E, ‖P‖ ≤ 1 ∧ IsSelfAdjoint P ∧
      Commute P Y ∧ Local V M Y (P * X * P) ∧
      pullback V (star (P - 1) * (P - 1)) ∈ A.commutant ∧
      ‖V Ω - P (V Ω)‖ ≤ ε) : Local V M Y X := by
  choose P hb hp hy hl hc hv using fun n : ℕ => h (1 / ((n:ℝ)+1)) (by positivity)
  have ht := cyclic_limit (T := (1 : E →L[ℂ] E)) hcyc hb hc
    (fun n => (norm_sub_rev _ _).trans_le (hv n))
  exact Local.of_cut hp ht hy hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
