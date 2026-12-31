module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Low.Transfer

/-! The transferred remainder detects every vector on the larger band and excludes extra directions there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Low

open Filter
open Network.Flow.Cut (probe synth synth_apply expansion expansion_apply weighted)
open scoped Topology RealInnerProductSpace

open Critical Stress Network.Flow
open Critical.Interaction (Kernel)
open Equator.Rigid (normalizedKernel)
open Network.Eliminate (low)
open Stress.Insertion.Radial (Band UnitRadius flow band_lower band_invariant band_mono)
open Stress.Multiple.Expansion (modes orthogonal_decay)

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p q B a b d D M : ℝ} {m : ℕ}

abbrev layer (K : Kernel 2) (Δ q : ℝ) := Band (magneticExtension K) Δ q

variable {x : Fin m → Cut.Combination} {w : Fin m → ℝ}

def observe (K : Kernel 2) (Δ p : ℝ) (x : Fin m → Cut.Combination) :
    layer K Δ p →ₗ[ℝ] Fin m → ℝ :=
  (probe (labels K Δ ∘ x)).toLinearMap.comp (layer K Δ p).subtype

namespace Evidence

theorem detect (h : Evidence K Δ B p b M x w) (s : Data Q K Δ) (hB : 1 < B)
    (hb : b < (B⁻¹)^q) (y : Hall K Δ) (hy : y ∈ layer K Δ q) :
    ‖y‖ ≤ M / ((B⁻¹)^q-b) * ‖probe (labels K Δ ∘ x) y‖ := by
  let u := labels K Δ ∘ x
  let T := radial K Δ B
  have ht := unit_inv hB
  have hl : (B⁻¹)^q * ‖y‖ ≤ ‖T y‖ := by
    have hh := band_lower s.conformal s.bounded hy ht
    rw [Real.rpow_neg ht.1.le,← div_eq_inv_mul] at hh
    rw [mul_comm]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos ht.1 _)).mp hh
  have he : T y = (T - expansion u w) y + weighted u w (probe u y) :=
    (sub_add_cancel _ _).symm
  have hr : ‖T y‖ ≤ b*‖y‖ + M*‖probe u y‖ := by
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add
      ((T-expansion u w).le_of_opNorm_le h.upper y)
      ((weighted u w).le_of_opNorm_le h.synthesis _))
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hb),mul_comm,sub_mul,sub_le_iff_le_add']
  exact hl.trans hr

theorem injective (h : Evidence K Δ B p b M x w) (s : Data Q K Δ) (hB : 1 < B)
    (hb : b < (B⁻¹)^q) (hd : d ≤ q) :
    Function.Injective (observe K Δ d x) := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
  have ht := h.detect s hB hb y.val (band_mono hd y.property)
  change probe (labels K Δ ∘ x) y.val = 0 at hy
  rw [hy,norm_zero,mul_zero] at ht
  exact Subtype.ext (norm_le_zero_iff.mp ht)

theorem lower_bound (h : Evidence K Δ B p b M x w) (s : Data Q K Δ) (hB : 1 < B)
    (hp : 0 ≤ p) (z : Fin m → ℝ) (hz : z ≠ 0) :
    synth (labels K Δ ∘ x) z ∉ (layer K Δ p)ᗮ := by
  intro hy
  let y := synth (labels K Δ ∘ x) z
  have ht := h.lower z hz
  rw [form] at ht
  have hd : ‖radial K Δ B y‖ ≤ (B⁻¹)^p * ‖y‖ :=
    orthogonal_decay s.conformal s.bounded hp (unit_inv hB) hy
  apply (sub_pos.mp ht).not_ge
  refine (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans_eq ?_)
  change ‖y‖ * ((B⁻¹)^p * ‖y‖) = (B⁻¹)^p * ‖y‖^2
  ring

end Evidence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Low
end
