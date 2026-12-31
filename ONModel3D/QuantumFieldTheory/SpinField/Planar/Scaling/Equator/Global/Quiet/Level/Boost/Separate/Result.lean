module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Separate.Middle
import Mathlib.Tactic.Positivity

/-! The terminal Gaussian loss forces the initial vector to vanish, first refining the mesh and then shrinking the comparison angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Separate

open Critical Filter MeasureTheory Real
open Recovery.Plane (space project vacuum)
open UniqueCFT.Modular
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {M : VonNeumannAlgebra H}
    {c a : ℝ} {X : Field 2 → ℝ}

theorem vanish {Ω : H} (hc : Cyclic M.commutant Ω) (j : space Q →ₗᵢ[ℂ] H)
    (hj : j (vacuum Q) = Ω) (U : ℝ → H →ₗᵢ[ℂ] H) (ζ : ℝ → H)
    (hζ : ContinuousAt ζ 0) {B c : ℝ} (hB : 0 ≤ B) (hc₀ : 0 < c)
    (h : ∀ᶠ L : ℝ in atTop, ∀ᶠ n : ℕ in atTop, Chain M j U ζ B c L n) : ζ 0 = 0 := by
  have h₁ (r : ℝ) (hr : 0 < r) : ‖ζ 0‖ ≤ B*(exp (π*(1+π)*r) - 1) := by
    let A := 2*(π*(1+π)*r) + B + ‖ζ 0‖ + π^2*r
    have hl : Tendsto (fun m : ℕ => ‖ζ (π/m)‖) atTop (𝓝 ‖ζ 0‖) :=
      (hζ.tendsto.comp (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).norm
    have he : Tendsto (fun m : ℕ => exp (A-c*r^2*m)) atTop (𝓝 0) := by
      have ht := tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
          (by positivity : 0 < c*r^2))
      simpa only [sub_eq_add_neg,exp_add,mul_zero,Function.comp_def] using ht.const_mul (exp A)
    have hb := he.const_add (B*(exp (π*(1+π)*r) - 1))
    rw [add_zero] at hb
    refine le_of_tendsto_of_tendsto hl hb ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hr).eventually h] with m hm hf
    have hu : Tendsto (fun k : ℕ => m*k) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k hm) tendsto_id
    obtain ⟨k,hk,hf'⟩ := ((eventually_gt_atTop (0 : ℕ)).and (hu.eventually hf)).exists
    exact middle hc hj hm hk hr hB hf'
  have ht : Tendsto (fun r : ℝ => B*(exp (π*(1+π)*r)-1)) (𝓝[>] 0) (𝓝 0) := by
    have ht' : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero,exp_zero,sub_self] using
      (((ht'.const_mul (π*(1+π))).rexp.sub_const 1).const_mul B)
  exact norm_le_zero_iff.mp (ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun _ hr => h₁ _ hr))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Separate
end
