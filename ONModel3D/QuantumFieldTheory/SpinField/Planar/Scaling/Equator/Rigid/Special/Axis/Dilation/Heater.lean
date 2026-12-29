module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Ends
public import UniqueCFT.Conformal.Diamond.ConeDomain
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! The heated orbit of a local algebra at one fixed time is a dense complex
subspace. It lies in the domain of every modular generator with room on both
sides, and the energy of such a generator is the scalar modular reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge
open UniqueCFT.Entropy.Sector UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground StandardAt boostAt boostAt_eq)
open Complex Filter Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {ρ τ t : ℝ} {x : E}
    {M : VonNeumannAlgebra E}

/-- The energy of a modular generator is the scalar reading of the algebra. -/
theorem energy_value (h : StandardAt M G.vacuum)
    (hx : x ∈ (group (standard h.1 h.2)).generatorDomain) :
    (⟪x, energy (group (standard h.1 h.2)) x⟫_ℂ).re = value G.vacuum x M := by
  have hr := (Space.regular_of_domain h hx).derivative
  have hd := HasDerivAt.inner ℂ (hasDerivAt_const (0:ℝ) x)
    (hasDerivAt_energy (group (standard h.1 h.2)) hx)
  have he (t : ℝ) : (group (standard h.1 h.2)).U t x = boostAt G.vacuum M (Real.exp t) x := by
    rw [boostAt_eq h, Real.log_exp]
    rfl
  simp only [he, inner_zero_left, add_zero, inner_smul_right] at hd
  have hu := hr.unique hd
  have hv := mul_left_cancel₀ I_ne_zero hu
  rw [← hv, ofReal_re]

namespace Space

variable (S : Space G T R)

include S

private theorem heat_half (hτ : 0 < τ) (hx : S.heat.T τ x = 0) : S.heat.T (τ/2) x = 0 := by
  have hp := half_pos hτ
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have hs := S.clock_continues.symmetric hp.le x (S.heat.T (τ/2) x)
  change ⟪x, S.heat.T (τ/2) (S.heat.T (τ/2) x)⟫_ℂ = ⟪S.heat.T (τ/2) x, S.heat.T (τ/2) x⟫_ℂ at hs
  rw [← hs, ← S.heat.add _ _ hp.le hp.le, add_halves, hx, inner_zero_right]

theorem heat_injective (hτ : 0 < τ) (hx : S.heat.T τ x = 0) : x = 0 := by
  have he (n : ℕ) : S.heat.T (τ * (1/2)^n) x = 0 := by
    induction n with
    | zero => simpa only [pow_zero, mul_one] using hx
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, mul_one_div]
      exact S.heat_half (by positivity) ih
  have hl : Tendsto (fun n : ℕ => τ * (1/2)^n) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n => mem_Ioi.mpr (by positivity)⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul τ
  exact tendsto_nhds_unique ((S.clock_continues.heat_tendsto x).comp hl)
    (tendsto_const_nhds.congr fun n => (he n).symm)

/-- The complex linear heat operator. -/
def heater (τ : ℝ) : E →L[ℂ] E := S.clock.act (UniqueCFT.Diamond.Domain.vertical τ)

theorem heater_apply (τ : ℝ) (x : E) : S.heater τ x = S.heat.T τ x := rfl

theorem heater_dense (hτ : 0 < τ) : DenseRange (S.heater τ) := by
  have hs : (S.heater τ).adjoint = S.heater τ := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact S.clock_continues.symmetric hτ.le x y
  have hk : LinearMap.ker (S.heater τ).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun x hx => S.heat_injective hτ hx
  change Dense (LinearMap.range (S.heater τ).toLinearMap : Set E)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure,
    ContinuousLinearMap.orthogonal_range, hs, hk]
  exact Submodule.bot_orthogonal_eq_top

/-- Heated vectors of the centered double cone at a fixed time. -/
def orbit (ρ τ : ℝ) : Submodule ℂ E where
  carrier := {x | Probe S ρ τ x}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨A,ha,rfl⟩ ⟨B,hb,rfl⟩
    exact ⟨A+B, add_mem ha hb, by rw [add_apply, map_add]⟩
  smul_mem' := by
    rintro c _ ⟨A,ha,rfl⟩
    exact ⟨c • A, (G.net.alg (core ρ)).toStarSubalgebra.smul_mem ha c,
      (map_smul (S.heater τ) c (A G.vacuum)).symm⟩

theorem orbit_dense (hρ : 0 < ρ) (hτ : 0 < τ) : Dense (S.orbit ρ τ : Set E) := by
  have hc := G.cyclic (core ρ) (core_open ρ) (core_nonempty hρ)
  intro y
  have h₁ := (S.heater_dense hτ) y
  refine closure_minimal ?_ isClosed_closure h₁
  rintro _ ⟨z,rfl⟩
  have h₂ := hc z
  refine map_mem_closure (S.heater τ).continuous h₂ ?_
  rintro _ ⟨A,rfl⟩
  exact ⟨A.val, A.property, rfl⟩

end Space
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
