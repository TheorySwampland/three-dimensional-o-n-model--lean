module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.AngleRate

/-!
# Fourth-power bound on the antisymmetric shell

The jet mass times the squared radius satisfies the same radial energy
inequality as the shear mass, with no vacuum term. The two color orders
have no scalar part, so positivity alone gives the bound.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT Stress Stress.Insertion
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open Stress.Insertion.Radial (Space Good state state_smooth inner_state spin conformal_spin)
open Stress.Shear (endpoints endpoints_good endpoints_smooth endpoints_fixed Direction)
open Stress.Shear.Angle (Regular Isotropic e radius_e pair_e)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ r : ℝ}

theorem hasDerivAt_mass (hc : G.IsConformal (fun _ => Δ)) (hr : 0 < r) (hr' : r < 1) :
    HasDerivAt (fun t => mass (shell G Δ t))
      (2 / r * rate (shell G Δ r) (shellD G Δ r)) r := by
  have hj (i : Fin 3) : HasDerivAt (fun t => jet (shell G Δ t) i)
      (r⁻¹ • jet (shellD G Δ r) i) r := by
    have hs := shell_smooth hc hr hr'
    have hd := shellD_deriv hc hr hr'
    fin_cases i
    · exact shell_derivative hc hr hr' _ (radius_e 0)
    · exact Shear.Angle.hasDerivAt_first hr hs hd (pair_e (by decide : (0 : Fin 3) ≠ 1))
    · exact Shear.Angle.hasDerivAt_first hr hs hd (pair_e (by decide : (0 : Fin 3) ≠ 2))
  unfold mass rate
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h := (hj i).norm_sq
  rw [real_inner_smul_right, ← mul_assoc, ← div_eq_mul_inv] at h
  exact h

/-- One extra power two turns the spin-one threshold into the threshold
of the general energy estimate. -/
theorem radial_energy (hΔ : 1 / 2 < Δ) (hc : G.IsConformal (fun _ => Δ)) :
    Shear.EnergyData (fun r => r ^ 2 * mass (shell G Δ r)) (fun _ => 0)
      (fun r => r ^ 2 * loss (shell G Δ r))
      (fun r => 2 * r * mass (shell G Δ r) +
        r ^ 2 * (2 / r * rate (shell G Δ r) (shellD G Δ r)))
      (fun _ => 0) Δ 0 := by
  refine ⟨hΔ, le_rfl, ?_⟩
  intro t ht ht'
  have ht₁ : t < 1 := by linarith
  have hi := shell_isotropic hc ht ht₁
  have hloc := local_bound (shell_gram hc ht ht₁) hi (shell_lowering G Δ ht) ht ht'
  have hn := mass_nonneg (shell G Δ t)
  refine ⟨mul_nonneg (sq_nonneg _) hn, le_rfl, by simp, le_rfl,
    mul_nonneg (sq_nonneg _) (loss_nonneg (shell_regular hc ht ht₁) hi (shell_odd hc ht ht₁)),
    ?_, hasDerivAt_const _ _, ?_⟩
  · have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact hp.mul (hasDerivAt_mass hc ht ht₁)
  · have hm : t / 2 * (2 * t * mass (shell G Δ t) +
        t ^ 2 * (2 / t * rate (shell G Δ t) (shellD G Δ t))) =
        t ^ 2 * (mass (shell G Δ t) + rate (shell G Δ t) (shellD G Δ t)) := by
      field_simp
    rw [hm, mul_zero, mul_zero, add_zero]
    have h₁ := mul_le_mul_of_nonneg_left hloc (sq_nonneg t)
    have h₂ : 0 ≤ 30 * t ^ 4 * (t ^ 2 * mass (shell G Δ t)) := by positivity
    linarith only [h₁, h₂]

theorem mass_bound (hΔ : 1 / 2 < Δ) (hc : G.IsConformal (fun _ => Δ)) :
    ∃ B : ℝ, ∀ t, 0 < t → t ≤ 1 / 4 → mass (shell G Δ t) ≤ B * t ^ 4 := by
  obtain ⟨B, hb⟩ := Shear.energy_bound (radial_energy hΔ hc)
  refine ⟨B, fun t ht ht' => ?_⟩
  have h := (div_le_iff₀ (by positivity)).mp (hb t ht ht')
  have hs := sq_pos_of_pos ht
  refine le_of_mul_le_mul_left (h.trans (le_of_eq ?_)) hs
  ring

/-- Along widths tending to zero the shell becomes a pure vector mode. -/
theorem loss_seq (hΔ : 1 / 2 < Δ) (hc : G.IsConformal (fun _ => Δ)) :
    ∃ R : ℕ → ℝ, Tendsto R atTop (𝓝[>] 0) ∧
      Tendsto (fun n => loss (shell G Δ (R n)) / (R n) ^ 4) atTop (𝓝 0) := by
  obtain ⟨R, hR, h⟩ := Shear.energy_deficit (radial_energy hΔ hc)
  refine ⟨R, hR, h.congr' ?_⟩
  filter_upwards [(tendsto_nhdsWithin_iff.mp hR).2] with n hn
  have hp : 0 < R n := hn
  field_simp

theorem shell_norm (hc : G.IsConformal (fun _ => Δ)) (hr : 0 < r) (hr' : r < 1)
    {x y : Point 2} (hx : radius x = 1) (hy : radius y = 1) :
    ‖shell G Δ r x‖ = ‖shell G Δ r y‖ := by
  obtain ⟨Q, hQ, he⟩ := UniqueCFT.exists_orthogonal_of_dotProduct_eq y x
    (by rw [← radius_sq, ← radius_sq, hx, hy])
  have h := shell_isotropic hc hr hr' Q hQ y y hy hy
  rw [he, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem shell_bound (hΔ : 1 / 2 < Δ) (hc : G.IsConformal (fun _ => Δ)) :
    ∃ B : ℝ, ∀ t, 0 < t → t ≤ 1 / 4 → ∀ x : Point 2, radius x = 1 →
      ‖shell G Δ t x‖ ^ 2 ≤ B * t ^ 4 := by
  obtain ⟨B, hb⟩ := mass_bound hΔ hc
  refine ⟨B, fun t ht ht' x hx => ?_⟩
  rw [shell_norm hc ht (by linarith) hx (radius_e 0)]
  exact (pole_le_mass _).trans (hb t ht ht')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
