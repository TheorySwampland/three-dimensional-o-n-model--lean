module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Packet

/-! A magnetic replacement may be a signed integral of ordinary
local tables. The same maximizing configuration handles every
packet in either copy of the angular trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter MeasureTheory Set NonGaussian
open Critical.Interaction (radius)
open Reheat (profile)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {t s Δ B v w : ℝ} {T : ℕ → ℝ} {P Q : FieldLaw 2} {N M : ℕ}

/-- Signed magnetic integration with an explicit total variation
cost. The arity is free to vary throughout the support. -/
def Mixture (P : FieldLaw 2) (Δ s : ℝ) (N : ℕ) (v B : ℝ) : Prop :=
  ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (c f : X → ℝ),
    Integrable c μ ∧ Integrable (fun x => c x * f x) μ ∧
      (∫ x, |c x| ∂μ) ≤ B ∧ (∀ᵐ x ∂μ, f x ∈ localClass P Δ N s) ∧
      v = ∫ x, c x * f x ∂μ

theorem Mixture.atom {x a : ℝ} (hx : x ∈ localClass P Δ N s) (ha : |a| ≤ B) :
    Mixture P Δ s N (a*x) B := by
  refine ⟨ℝ,inferInstance,Measure.dirac 0,fun _ => a,fun _ => x,integrable_const _,
    integrable_const _,?_,Eventually.of_forall fun _ => hx,?_⟩
  · simpa using ha
  simp

theorem Mixture.bound (hv : Mixture P Δ s N v B)
    (hw : ∀ x ∈ localClass P Δ N s, |x| ≤ |w|) : |v| ≤ B * |w| := by
  obtain ⟨X,m,μ,c,f,hc,_,hc',hf,rfl⟩ := hv
  have hl : ∀ᵐ x ∂μ, ‖c x * f x‖ ≤ |c x| * |w| := by
    filter_upwards [hf] with x hx
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hw _ hx) (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hc.abs.mul_const |w|) hl).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hc' (abs_nonneg _)

namespace Arrangement

def difference (a : Arrangement M s) (P : FieldLaw 2) : ℝ :=
  Sign.product P (Sign.neutral a.pairs) a.x / profile P (radius (a.x 0 - a.x 1)) -
    Sign.cosine P (Sign.neutral a.pairs) (Sign.tail a.x)

/-- The price of removing the weight of a magnetic table is exactly
the reciprocal product of the assigned distance factors. -/
theorem mixture (a : Arrangement M s) (P : FieldLaw 2) (Δ : ℝ)
    (hs : 1 ≤ s) (hm : M ≤ N) :
    Mixture P Δ s N (a.difference P) (∏ i, Sign.tail a.d i ^ Δ)⁻¹ := by
  have hp : 0 < ∏ i, Sign.tail a.d i ^ Δ := Finset.prod_pos fun i _ =>
    Real.rpow_pos_of_pos (a.factors.interval i.succ.succ).1 _
  have hx := localClass_mono hs hm P Δ (show a.response P Δ ∈ localClass P Δ M s from ⟨a,rfl⟩)
  have ht := Mixture.atom (a := (∏ i, Sign.tail a.d i ^ Δ)⁻¹) hx
    (abs_of_pos (inv_pos.mpr hp)).le
  rwa [show (∏ i, Sign.tail a.d i ^ Δ)⁻¹ * a.response P Δ = a.difference P
    from inv_mul_cancel_left₀ hp.ne' _] at ht

end Arrangement

/-- One maximal response bounds all signed superpositions in the
whole class. The bound is simultaneous in their coefficients and
underlying measures. -/
theorem common_mixture (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t u Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hg : Relative (profile P)) (hs : 1 ≤ s) (Δ : ℝ) (hn : 1 ≤ N) :
    ∃ w ∈ localClass P Δ N s, ∀ v B, Mixture P Δ s N v B → |v| ≤ B * |w| := by
  obtain ⟨w,hw,hh⟩ := common_witness hν hS hp h hT ht hg hs Δ hn
  exact ⟨w,hw,fun _ _ hv => hv.bound (hh N le_rfl)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
