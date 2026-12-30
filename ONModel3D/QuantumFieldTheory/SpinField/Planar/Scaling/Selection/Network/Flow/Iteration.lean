module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.LinearKit
import Mathlib.Tactic.Positivity

/-! Iterating a centered chain in radial coordinates. Between two marked
spheres the radial semigroup acts after the finite-rank subtraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical.Interaction (Kernel)
open Mobius (Inner sphere)
open Mobius.Table (Kit Clean state cut mark run stretch zoom_zero stretch_stretch act)
open Stress (magneticExtension)
open Stress.Insertion.Radial (Space UnitRadius flow)
open MvPolynomial
open scoped InnerProductSpace

variable {κ : Type} [Fintype κ] {K : Kernel 2} {Δ r B : ℝ} {k : Kit κ}

/-- A dilation by one leaves all tables unchanged. -/
theorem stretch_one (Δ : ℝ) (T : Mobius.Table) : stretch Δ 1 T = T := by
  refine DFunLike.congr_fun (g := AlgHom.id ℝ Mobius.Table) (algHom_ext fun v => ?_) T
  rw [stretch,Mobius.Table.push_X,Real.one_rpow,C_1,one_smul,one_mul]
  rfl

theorem mark_centered (K : Kernel 2) (Δ : ℝ) (k : Kit κ) (hr : 0 < r) (T : Mobius.Table) :
    mark K Δ k 0 r (stretch Δ r T) = stretch Δ r (cut K Δ k.entry k.inner k.outer T) := by
  rw [mark,smul_zero,neg_zero,zoom_zero,zoom_zero,stretch_stretch Δ (inv_pos.mpr hr) hr,
    inv_mul_cancel₀ hr.ne',stretch_one]

namespace LinearKit

variable {f : (κ → ℝ) →L[ℝ] Space (magneticExtension K) Δ}
    {g : Space (magneticExtension K) Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    {T Y : Mobius.Table} {x : Space (magneticExtension K) Δ}
    (h : LinearKit K Δ k f g D) (hc : Thermal.Dose.Leg.Geometry K Δ)

include h hc

theorem iterate (hB : 1 ≤ B) (hr : 0 < r) (hT : Paired K Δ T x) (n : ℕ) :
    ∃ U, run K Δ k B 0 r n (stretch Δ r T) = stretch Δ (r * B^n) U ∧
      Paired K Δ U ((Channel.rest (flow (magneticExtension K) Δ B⁻¹) f g D ^ n) x) := by
  have hB₀ := zero_lt_one.trans_le hB
  have ht : UnitRadius B⁻¹ := ⟨inv_pos.mpr hB₀,inv_le_one_of_one_le₀ hB⟩
  induction n with
  | zero =>
    rw [run,pow_zero,pow_zero,mul_one]
    exact ⟨T,rfl,hT⟩
  | succ n ih =>
    obtain ⟨U,hu,hU⟩ := ih
    have hn := mul_pos hr (pow_pos hB₀ n)
    have hn' := mul_pos hr (pow_pos hB₀ (n+1))
    have hs := (h.subtract hc hU).shrink hc ht
    have hr' : r * B^(n+1) * B⁻¹ = r * B^n := by
      rw [pow_succ,mul_assoc,mul_assoc,mul_inv_cancel₀ hB₀.ne',mul_one]
    refine ⟨stretch Δ B⁻¹ (cut K Δ k.entry k.inner k.outer U),?_,?_⟩
    · rw [run,hu,mark_centered _ _ _ hn,stretch_stretch Δ hn' ht.1,hr']
    · rw [pow_succ']
      exact hs

theorem read_run (hB : 1 ≤ B) (hr : 0 < r) (hT : Paired K Δ T x) (n : ℕ)
    (hY : Y ∈ Clean (Inner 0 1)) :
    Mobius.Table.value K (stretch Δ (r * B^n) (act Δ (sphere 0 1 one_pos) Y) *
      run K Δ k B 0 r n (stretch Δ r T)) =
      ⟪state K Δ Y,(Channel.rest (flow (magneticExtension K) Δ B⁻¹) f g D ^ n) x⟫_ℝ := by
  obtain ⟨U,hu,hU⟩ := h.iterate hc hB hr hT n
  rw [hu]
  exact hU.read_stretch hc (mul_pos hr (pow_pos (zero_lt_one.trans_le hB) n)) hY

/-- A chain whose innermost sphere is one long step outside the input. -/
theorem read_next (hB : 1 ≤ B) (hT : Paired K Δ T x) (n : ℕ)
    (hY : Y ∈ Clean (Inner 0 1)) :
    Mobius.Table.value K (stretch Δ (B^(n+1)) (act Δ (sphere 0 1 one_pos) Y) *
      run K Δ k B 0 B n T) =
      ⟪state K Δ Y,(Channel.rest (flow (magneticExtension K) Δ B⁻¹) f g D ^ n)
        (flow (magneticExtension K) Δ B⁻¹ x)⟫_ℝ := by
  have hB₀ := zero_lt_one.trans_le hB
  have ht : UnitRadius B⁻¹ := ⟨inv_pos.mpr hB₀,inv_le_one_of_one_le₀ hB⟩
  have he := h.read_run hc hB hB₀ (hT.shrink hc ht) n hY
  rwa [stretch_stretch Δ hB₀ ht.1,mul_inv_cancel₀ hB₀.ne',stretch_one,← pow_succ'] at he

end LinearKit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
