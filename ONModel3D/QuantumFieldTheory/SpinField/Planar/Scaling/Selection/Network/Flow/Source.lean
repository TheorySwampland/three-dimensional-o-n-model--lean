module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Frequency
import Mathlib.Tactic.Linarith

/-! An orthonormal family exhausting a radial energy gives a channel. The state of each component may be expressed in a common positive unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical
open Stress (magneticExtension)
open Stress.Insertion.Radial (Eigen)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped InnerProductSpace

namespace Source

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {r : ℕ}

/-- Synthesis from the components of an eigenspace. -/
def embed (v : Fin r → H) : (Fin r → ℝ) →L[ℝ] H :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i).smulRight (v i)

theorem apply (v : Fin r → H) (y : Fin r → ℝ) :
    embed v y = ∑ i, y i • v i := by
  rw [embed,_root_.sum_apply]
  rfl

theorem single (v : Fin r → H) (i : Fin r) (a : ℝ) :
    (a • embed v) (Pi.single i 1) = a • v i := by
  rw [_root_.smul_apply,apply]
  simp [Pi.single_apply,ite_smul]

theorem injective {v : Fin r → H} (hv : Orthonormal ℝ v) {a : ℝ} (ha : 0 < a) :
    Function.Injective (a • embed v) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  change a • embed v y = 0 at hy
  have he : embed v y = 0 := (smul_eq_zero.mp hy).resolve_left ha.ne'
  funext i
  have h : ⟪v i,embed v y⟫_ℝ = 0 := by rw [he,inner_zero_right]
  rw [apply,inner_sum] at h
  simpa only [real_inner_smul_right,orthonormal_iff_ite.mp hv,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Pi.zero_apply] using h

variable {Q : FieldLaw 2} {Δ p B : ℝ} {κ : Type} [Fintype κ]
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ} {v : Fin r → space Q Δ}

theorem channel (s : Letter.Packet.Field.Radial.System Q Δ) (hB : 1 < B) (hp : p ≤ 3)
    (h : Control (radial (normalizedKernel Q) Δ B) f g D (B^3)) {a : ℝ} (ha : 0 < a)
    (hv : Orthonormal ℝ v)
    (he : ∀ i, Eigen (magneticExtension (normalizedKernel Q)) Δ p (v i))
    (hs : ∀ x, Eigen (magneticExtension (normalizedKernel Q)) Δ p x →
      x = ∑ i, ⟪x,v i⟫_ℝ • v i) :
    Channel (B^p • radial (normalizedKernel Q) Δ B) f g D (a • embed v) (1/2) := by
  have hb := one_pos.trans hB
  have hβ := Real.rpow_le_rpow_of_exponent_le hB.le hp
  rw [Real.rpow_ofNat] at hβ
  have hp' : p < 44 := by linarith only [hp]
  refine h.channel (Real.rpow_nonneg hb.le _) hβ ?_ ?_ (injective hv ha)
  · intro y
    apply (radial_fixed_iff s hB hp').mpr
    intro u hu
    rw [_root_.smul_apply,apply,map_smul,map_sum,smul_comm (u^p)]
    refine congrArg (a • ·) ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,he i u hu,smul_comm]
  · intro x hx
    have hm := hs x ((radial_fixed_iff s hB hp').mp hx)
    refine ⟨a⁻¹ • (fun i => ⟪x,v i⟫_ℝ),?_⟩
    rw [_root_.smul_apply,map_smul,smul_inv_smul₀ ha.ne',apply]
    exact hm

end Source

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
